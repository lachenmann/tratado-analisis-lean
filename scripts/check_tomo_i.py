"""Cotejo de las tablas locales del tomo I, revisión c2c2cb5e de Matemática Abierta."""
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
# Por capítulo, número de entradas numeradas en cada sección desde §n.1.
# El subtítulo «Inventario axiomático» comparte número con la convención 0.1.1.
SECTIONS = (
    (3, 14, 7, 7, 8, 16, 9),  # 0
    (10, 8, 8, 7, 9, 15),  # 1
    (2, 4, 4, 6, 4, 3, 2, 4, 6),  # 2
    (7, 6, 9, 6, 3, 9, 10, 5, 9),  # 3
    (11, 4, 3, 3, 2, 5, 5, 3),  # 4
    (3, 2, 3, 3, 4),  # 5
    (5, 3, 13, 8, 7, 5, 11, 16),  # 6
    (1, 1, 1, 2, 7),  # 7
    (5, 3, 5, 4, 1, 3, 7),  # 8
    (0, 5, 2, 4, 4, 7, 10, 6, 5, 4),  # 9
    (3, 9, 5, 8, 9, 2),  # 10
    (4, 1, 2, 5, 2, 1, 7, 1, 4),  # 11
    (6, 9, 2, 5, 3, 8, 2, 3),  # 12
    (5, 8, 7, 5, 5, 6, 4, 8, 7, 7, 6, 8),  # 13
    (6, 7, 7, 2, 3, 5, 7, 6, 9, 6, 7, 1),  # 14
    (5, 9, 11, 11, 9, 8, 6, 11, 9),  # 15
    (5, 5, 8, 6, 7, 9),  # 16
    (5, 5, 5, 6, 7, 8),  # 17
    (8, 3, 4, 5, 5, 3, 7, 2, 4),  # 18
    (6, 3, 4, 4, 5, 5, 5, 7),  # 19
    (6, 4, 3, 3, 5, 5, 4, 9),  # 20
    (5, 9, 5, 6, 8, 7, 5, 5, 8),  # 21
    (4, 4, 6, 4, 5, 4),  # 22
    (7, 5, 4, 5, 6, 7, 7),  # 23
    (7, 6, 4, 4, 4, 4, 5, 6, 7),  # 24
)


def check_chapter(chapter, counts):
    docs = [ROOT / "docs" / f"CIERRE-C{chapter:02}.md"]
    if chapter == 0:
        docs.append(ROOT / "docs" / "COTEJO-C00-S06.md")
    expected = {
        f"{chapter}.{section}.{item}"
        for section, count in enumerate(counts, start=1)
        for item in range(1, count + 1)
    }
    entries = Counter()
    for doc in docs:
        content = doc.read_text(encoding="utf-8-sig")
        for row in content.splitlines():
            if not row.startswith("|"):
                continue
            fields = row.split("|")
            match = re.search(rf"\b{chapter}\.\d+\.\d+\b", fields[1])
            if match and any(field.strip() for field in fields[2:]):
                entries[match.group()] += 1
        for path in re.findall(r"\]\(((?:\.\.?/)?[^:/#)\s][^:#)\s]*\.(?:lean|md))(?=[)#])", content):
            if not (doc.parent / path).is_file():
                raise SystemExit(f"{doc.name}: enlace local roto a {path}")
    if set(entries) != expected:
        raise SystemExit(f"C{chapter}: faltan {sorted(expected - entries.keys())}, "
                         f"sobran {sorted(entries.keys() - expected)}")
    repeated = [key for key, n in entries.items() if n > 1]
    if repeated:
        raise SystemExit(f"C{chapter}: filas duplicadas {repeated}")
    return len(expected)


if __name__ == "__main__":
    total = sum(check_chapter(n, counts) for n, counts in enumerate(SECTIONS))
    print(f"PASS: {total} entradas en los cotejos de {len(SECTIONS)} capítulos del tomo I.")
