import TratadoAnalisis.Chapter15.Balls

/-! Representación por separación y grafos de operaciones sobre el conjunto potencia de §15. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

/-- Separación sobre el portador original y lectura de una parte de ese portador. -/
def encode (A : Set (El F)) : ZFSet.{u} :=
  ZFSet.sep (fun v => ∃ x ∈ A, x.val = v) F.S

def decode (F : OrderedFieldData.{u}) (s : ZFSet.{u}) : Set (El F) := {x | x.val ∈ s}

theorem encoded_sub (A : Set (El F)) : encode A ⊆ F.S :=
  fun _ h => (ZFSet.mem_sep.mp h).1

theorem encoded_part (A : Set (El F)) : encode A ∈ ZFSet.powerset F.S :=
  ZFSet.mem_powerset.mpr (encoded_sub A)

theorem mem_encode : x.val ∈ encode A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y, a, e⟩ := (ZFSet.mem_sep.mp h).2
    exact El.ext e ▸ a
  · exact fun h => ZFSet.mem_sep.mpr ⟨x.mem, x, h, rfl⟩

theorem decode_encode (A : Set (El F)) : decode F (encode A) = A :=
  Set.ext fun _ => mem_encode

theorem encode_decode {s : ZFSet.{u}} (h : s ⊆ F.S) : encode (decode F s) = s := by
  apply ZFSet.ext
  intro v
  constructor
  · intro a
    obtain ⟨x, hx, rfl⟩ := (ZFSet.mem_sep.mp a).2
    exact hx
  · exact fun a => ZFSet.mem_sep.mpr ⟨h a, ⟨v, h a⟩, a, rfl⟩

theorem encode_injective : Function.Injective (@encode F) := by
  intro A B h
  exact (decode_encode A).symm.trans ((congrArg (decode F) h).trans (decode_encode B))

/-- El grafo se separa una sola vez para cualquier operador de partes. -/
def onParts (T : Set (El F) → Set (El F)) :=
  functionOfRelation (ZFSet.powerset F.S) (ZFSet.powerset F.S)
    (fun s t => t = encode (T (decode F s)))

theorem parts_function (T : Set (El F) → Set (El F)) :
    IsFunctionTriple (ZFSet.powerset F.S) (ZFSet.powerset F.S) (onParts T) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  exact fun _ _ => ⟨_, ⟨encoded_part _, rfl⟩, fun _ h => h.2⟩

theorem parts_value (T : Set (El F) → Set (El F)) {s t : ZFSet.{u}}
    (h : s ⊆ F.S) :
    FunctionValue (ZFSet.powerset F.S) (ZFSet.powerset F.S) (onParts T) s t ↔
      t = encode (T (decode F s)) := by
  rw [onParts, functionOfRelation_value_iff]
  exact ⟨fun k => k.2.2, fun e => ⟨ZFSet.mem_powerset.mpr h, e.symm ▸ encoded_part _, e⟩⟩

theorem parts_apply (T : Set (El F) → Set (El F)) (A : Set (El F)) :
    FunctionValue (ZFSet.powerset F.S) (ZFSet.powerset F.S)
      (onParts T) (encode A) (encode (T A)) := by
  rw [parts_value T (encoded_sub A), decode_encode]

/-- Toda familia definida por un predicado de partes vive en la potencia. -/
def family (P : Set (El F) → Prop) :=
  ZFSet.sep (fun s => P (decode F s)) (ZFSet.powerset F.S)

theorem mem_family (P : Set (El F) → Prop) : encode A ∈ family P ↔ P A := by
  rw [family, ZFSet.mem_sep, decode_encode]
  exact ⟨And.right, fun h => ⟨encoded_part A, h⟩⟩

end

end TratadoAnalisis.Chapter15
