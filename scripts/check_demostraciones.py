"""Verifica el índice de pruebas y, opcionalmente, la edición web del tomo I."""

import argparse
import csv
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "certificates" / "tomo-i"
CC = {"15.8.9", "16.2.4", "17.2.4", "18.4.3", "18.4.4", "18.4.5"}


def require(ok, reason):
    if not ok:
        raise SystemExit(f"Error de cotejo: {reason}")


@lru_cache(maxsize=None)
def read(path):
    return path.read_text(encoding="utf-8-sig")


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def table(name, size):
    with (DATA / (name + ".tsv")).open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require(len(rows) == size, name)
    return rows


# Se consultan las constantes del entorno ya compilado, sin ejecutar
# instrucciones suministradas por la copia del manuscrito.
PROBE = r"""
open Lean Elab Command
set_option maxHeartbeats 0
-- Se compara la forma del principio, sin depender del nombre de la variable.
def isExcludedMiddle : Expr → Bool
  | .forallE _ (.sort .zero) body _ =>
    match body with
    | .app (.app (.const `Or _) (.bvar 0)) (.app (.const `Not _) (.bvar 0)) => true
    | _ => false
  | _ => false

run_cmd do
  let env ← getEnv
  let names := (← IO.FS.lines "certificates/tomo-i/inventario.tsv").toList.drop 1
  for line in names do
    let n := (line.splitOn "\t").head!.toName
    let some d := env.find? n | throwError "Declaración ausente: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Sin módulo: {n}"
    let owner := env.header.moduleNames[idx.toNat]!
    let kind := match d with
      | .thmInfo _ => "thm"
      | .defnInfo _ => "def"
      | .inductInfo _ => "ind"
      | _ => "other"
    let cc := d.type.getUsedConstants.contains `TratadoAnalisis.Chapter15.CountableChoice
    let em := (d.type.find? isExcludedMiddle).isSome
    let mut axioms := #[]
    if kind == "thm" then
      for ax in (← collectAxioms n) do
        axioms := axioms.push ax.toString
    IO.println s!"TA\t{n}\t{owner}\t{kind}\t{d.type.hash}\t{cc}\t{em}\t{String.intercalate " " axioms.toList}"
"""


def inspect_lean():
    modules = read(DATA / "modulos.txt")
    require(all(re.fullmatch(r"import (Lean|TratadoAnalisis\.[\w.]+)", m)
                for m in modules.splitlines()), "importaciones")
    with tempfile.TemporaryDirectory(prefix="ta-cotejo-") as d:
        probe = Path(d) / "Cotejo.lean"
        probe.write_text(modules + "\n" + PROBE, encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                              stdout=subprocess.PIPE, encoding="utf-8")
    require(proc.returncode == 0, proc.stdout[-1500:])
    data = {}
    for line in proc.stdout.splitlines():
        if line.startswith("TA\t"):
            _, name, owner, kind, typ, cc, em, ax = line.split("\t")
            data[name] = (owner, kind, typ, cc == "true", set(ax.split()), em == "true")
    return data


def check_web(root, row):
    name = row["seccion"]
    k = row["numero"]
    ch, sec, _ = k.split(".")
    require(name == f"_tratado-cap{int(ch)}-{int(sec):02}.md", k)
    if root:
        body = read(root / "libros" / "capitulos" / name)
        require(digest(body) == row["sha256_lf"], f"cambió {name}")
        require(body.count("{#" + row["ancla"] + "}") == 1, k)
        if "prueba" in row:
            require(f"docs/pruebas/C{int(ch):02}.md#s{ch}-{sec})" in body, k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--web", type=Path, help="raíz de la copia de matematica-abierta")
    args = parser.parse_args()
    inv = table("inventario", 5211)
    records = table("declaraciones", 1961)
    proofs = table("pruebas", 830)
    passages = table("pasajes", 216)
    names = {r["nombre"] for r in inv}
    require(len(names) == len(inv), "nombres repetidos")
    require(len({p["prueba"] for p in proofs}) == 830, "identificadores de prueba")
    require(len({p["resultado"] for p in proofs}) == 830, "identificadores de resultado")
    require(len({p["numero"] for p in proofs}) == 830, "numeración")
    require(len({p["numero"] for p in passages}) == 64, "pasajes")
    require(len({p["nombre"] for p in passages} & names) == 216, "vínculos de pasajes")
    for row in proofs + passages:
        check_web(args.web, row)
    for r in records:
        module = r["modulo"]
        require(re.fullmatch(r"TratadoAnalisis\.[\w.]+", module), module)
        source = read(ROOT / (module.replace(".", "/") + ".lean")).splitlines()
        frag = "\n".join(source[int(r["primera"]) - 1:int(r["ultima"])])
        require(frag and digest(frag) == r["sha256_lf"], r["nombre"])
    actual = inspect_lean()
    require(set(actual) == names, "inventario")
    for r in inv:
        name = r["nombre"]
        require(actual[name][:2] == (r["modulo"], r["clase"]), name)
        require(actual[name][4] <= {"propext", "Quot.sound", "Classical.choice"}, name)
    hist = read(ROOT / "certificates" / "v0.2.0" / "AXIOMAS.txt")
    allowed = {x.split("|")[0] for x in hist.splitlines() if "Classical.choice" in x}
    allowed.add("TratadoAnalisis.Naturals.Recursion.mem_restrictGraph")
    require({n for n in names if "Classical.choice" in actual[n][4]} == allowed,
            "dependencias de elección del inventario")
    chosen = set()
    for r in records:
        n = r["nombre"]
        owner, kind, typ, _, ax, _ = actual[n]
        require((owner, kind, typ) == (r["modulo"], "thm", r["tipo_lean"]), n)
        require(ax <= {"propext", "Quot.sound"}, n)
        chosen.add(n)
    covered = set()
    for p in proofs:
        k = p["numero"]
        ids = set(p["teoremas"].split(","))
        require(ids and ids <= chosen, k)
        covered.update(ids)
        chapter = int(k.split(".")[0])
        doc = read(ROOT / "docs" / "pruebas" / f"C{chapter:02}.md")
        ref = p["prueba"] + " · " + p["resultado"]
        require(doc.count(ref) == 1, ref)
        block = doc.split(ref)[1].split("\n##")[0]
        require(all("[" + chr(96) + n + chr(96) + "](" in block for n in ids), k)
        links = [line for line in block.splitlines() if line.startswith("- [")]
        require(len(links) == len(ids), k)
        for line in links:
            name = line.split(chr(96))[1]
            require(name in ids and actual[name][5] == line.endswith("tercero excluido explícito"),
                    f"tercero excluido en {k}: {name}")
        require((k in CC) == (p["hipotesis_cc"] == "CC") ==
                any(actual[n][3] for n in ids), k)
    require(covered == chosen and len(chosen) == 1961, "cobertura")
    print("PASS: 830 pruebas, 1961 teoremas, 6 casos condicionales y 216 vínculos a 64 pasajes.")
    if args.web:
        print("PASS: secciones y anclas en la copia web indicada.")
    print("El control formal no interpreta automáticamente el razonamiento en español.")


if __name__ == "__main__":
    main()
