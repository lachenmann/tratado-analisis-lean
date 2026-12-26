import TratadoAnalisis.Chapter15.Subsets
import TratadoAnalisis.Chapter15.Closed
import TratadoAnalisis.Foundations.IndexedFamily

/-! Familias indexadas de §0.6.16. Unión e intersección relativas sobre el portador. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.IndexedFamily

variable {I g i s : ZFSet.{u}}

/-- El valor en un índice se recupera del triple por unicidad. -/
def partAt (F : OrderedFieldData.{u}) (_h : IsIndexedSetFamily I F.S g) (_hi : i ∈ I) :=
  decode F (uniqueOutput (ZFSet.powerset F.S)
    (fun s => FunctionValue I (ZFSet.powerset F.S) g i s))

theorem part_value (h : IsIndexedSetFamily I F.S g) (hi : i ∈ I) :
    FunctionValue I (ZFSet.powerset F.S) g i (encode (partAt F h hi)) := by
  have k := output_spec (functionValue_exists_unique (TA_PRO_00014_mem_functionSpace_iff.mpr h) hi)
  unfold partAt
  rw [encode_decode (ZFSet.mem_powerset.mp k.1)]
  exact k.2

theorem part_eq (h : IsIndexedSetFamily I F.S g) (hi : i ∈ I)
    (v : FunctionValue I (ZFSet.powerset F.S) g i s) : encode (partAt F h hi) = s :=
  functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr h) hi (part_value h hi) v

def readFamily (F : OrderedFieldData.{u}) (h : IsIndexedSetFamily I F.S g) :
    {i // i ∈ I} → Set (El F) := fun i => partAt F h i.property

theorem indexed_union (h : IsIndexedSetFamily I F.S g) :
    encode (unionOf (readFamily F h)) = indexedUnion I F.S g := by
  apply ZFSet.ext
  intro v
  constructor
  · intro a
    obtain ⟨x, ⟨i, t⟩, rfl⟩ := (ZFSet.mem_sep.mp a).2
    exact (mem_indexedUnion_iff h).mpr ⟨_, i.property, _, part_value h i.property, mem_encode.mpr t⟩
  · intro a
    obtain ⟨i, hi, s, t, b⟩ := (mem_indexedUnion_iff h).mp a
    rw [← part_eq h hi t] at b
    have k := indexedUnion_subset h a
    exact ZFSet.mem_sep.mpr ⟨k, ⟨v, k⟩, ⟨⟨i, hi⟩, mem_encode.mp b⟩, rfl⟩

theorem indexed_inter (h : IsIndexedSetFamily I F.S g) :
    encode (interOf (readFamily F h)) = indexedInter I F.S g := by
  apply ZFSet.ext
  intro v
  constructor
  · intro a
    obtain ⟨x, t, rfl⟩ := (ZFSet.mem_sep.mp a).2
    refine mem_indexedInter_iff.mpr ⟨x.mem, fun i hi s k => ?_⟩
    rw [← part_eq h hi k]
    exact mem_encode.mpr (t ⟨i, hi⟩)
  · intro a
    obtain ⟨k, b⟩ := mem_indexedInter_iff.mp a
    exact ZFSet.mem_sep.mpr ⟨k, ⟨v, k⟩, fun i =>
      mem_encode.mp (b _ i.property _ (part_value h i.property)), rfl⟩

theorem indexed_open (h : IsIndexedSetFamily I F.S g)
    (k : ∀ i, OpenSet (readFamily F h i)) : OpenSet (decode F (indexedUnion I F.S g)) := by
  rw [← indexed_union h, decode_encode]
  exact open_unionOf k

theorem indexed_closed (em : ∀ p : Prop, p ∨ ¬p) (h : IsIndexedSetFamily I F.S g)
    (k : ∀ i, ClosedSet (readFamily F h i)) : ClosedSet (decode F (indexedInter I F.S g)) := by
  rw [← indexed_inter h, decode_encode]
  exact closed_interOf em k

theorem family_union (P : Set (El F) → Prop) :
    encode (unionOf (fun V : {V // P V} => V.val)) = ZFSet.sUnion (family P) := by
  apply ZFSet.ext
  intro v
  constructor
  · intro h
    obtain ⟨x, ⟨V, a⟩, rfl⟩ := (ZFSet.mem_sep.mp h).2
    exact ZFSet.mem_sUnion.mpr ⟨encode V.val, (mem_family P).mpr V.property, mem_encode.mpr a⟩
  · intro h
    obtain ⟨s, t, a⟩ := ZFSet.mem_sUnion.mp h
    obtain ⟨l, p⟩ := ZFSet.mem_sep.mp t
    have hv := ZFSet.mem_powerset.mp l a
    exact ZFSet.mem_sep.mpr ⟨hv, ⟨v, hv⟩, ⟨⟨decode F s, p⟩, a⟩, rfl⟩

end

end TratadoAnalisis.Chapter15
