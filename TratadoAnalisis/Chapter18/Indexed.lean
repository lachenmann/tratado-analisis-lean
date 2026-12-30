import TratadoAnalisis.Chapter18.Finite

/-! §§18.1.3–7. Paso entre la enumeración de índices y una parte finita
del dominio original de la familia. -/

namespace TratadoAnalisis.Chapter18

universe u v

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {K A B D : Set (El F)}

open Foundations.IndexedFamily

variable {I J g : ZFSet.{u}}

theorem finite_indices (h : FiniteSet J) (k : J ⊆ I) :
    ∃ l : List {i // i ∈ I}, ∀ i : {i // i ∈ I}, i.val ∈ J ↔ i ∈ l := by
  obtain ⟨l, hl⟩ := h.listed
  let e : {i // i ∈ l} → {i // i ∈ I} := fun i => ⟨i.val, k ((hl _).mpr i.property)⟩
  refine ⟨l.attach.map e, fun i => ?_⟩
  constructor
  · intro t
    exact List.mem_map.mpr ⟨⟨i.val, (hl _).mp t⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  · intro t
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp t
    exact (hl _).mpr j.property

def indexSet (l : List {i // i ∈ I}) := ZFSet.sep (fun x => x ∈ l.map Subtype.val) I

theorem indexSet_mem {l : List {i // i ∈ I}} {i : {i // i ∈ I}} :
    i.val ∈ indexSet l ↔ i ∈ l := by
  constructor
  · intro t
    obtain ⟨j, hj, he⟩ := List.mem_map.mp (ZFSet.mem_sep.mp t).2
    exact (show j = i from Subtype.ext he) ▸ hj
  · exact fun t => ZFSet.mem_sep.mpr ⟨i.property, List.mem_map.mpr ⟨i, t, rfl⟩⟩

theorem finite_subcover_iff (em : ∀ p : Prop, p ∨ ¬p) (U : {i // i ∈ I} → Set (El F)) :
    (∃ l, Subcover K U l) ↔
      ∃ J : ZFSet.{u}, J ⊆ I ∧ FiniteSet J ∧
        ∀ x ∈ K, ∃ i : {i // i ∈ I}, i.val ∈ J ∧ x ∈ U i := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨indexSet l, fun _ t => (ZFSet.mem_sep.mp t).1,
      finite_of_list em (l.map Subtype.val) (fun _ t => (ZFSet.mem_sep.mp t).2), ?_⟩
    intro x hx
    obtain ⟨i, hi, t⟩ := hl x hx
    exact ⟨i, indexSet_mem.mpr hi, t⟩
  · rintro ⟨J, sub, h, hc⟩
    obtain ⟨l, hl⟩ := finite_indices h sub
    refine ⟨l, fun x hx => ?_⟩
    obtain ⟨i, hi, t⟩ := hc x hx
    exact ⟨i, (hl i).mp hi, t⟩

theorem indexed_covers (h : IsIndexedSetFamily I F.S g) :
    Covers K (readFamily F h) ↔ encode K ⊆ indexedUnion I F.S g := by
  rw [← indexed_union h]
  constructor
  · intro hc z hz
    obtain ⟨x, hx, rfl⟩ := (ZFSet.mem_sep.mp hz).2
    exact mem_encode.mpr (hc x hx)
  · exact fun sub _ hx => mem_encode.mp (sub (mem_encode.mpr hx))

theorem Compact.indexed (em : ∀ p : Prop, p ∨ ¬p) (hk : Compact K)
    (h : IsIndexedSetFamily I F.S g) (ho : ∀ i, OpenSet (readFamily F h i))
    (hc : encode K ⊆ indexedUnion I F.S g) :
    ∃ J : ZFSet.{u}, J ⊆ I ∧ FiniteSet J ∧
      ∀ x ∈ K, ∃ i : {i // i ∈ I}, i.val ∈ J ∧ x ∈ readFamily F h i :=
  (finite_subcover_iff em _).mp (hk _ ho ((indexed_covers h).mpr hc))

theorem compact_finite (h : FiniteSet (encode K)) : Compact K := by
  obtain ⟨l, hl⟩ := finite_indices h (encoded_sub K)
  let U (i : {i // i ∈ F.S}) : Set (El F) := {⟨i.val, i.property⟩}
  have e : K = {x | ∃ i ∈ l, x ∈ U i} := by
    apply Set.ext
    intro x
    constructor
    · exact fun hx => ⟨⟨x.val, x.mem⟩, (hl _).mp (mem_encode.mpr hx), rfl⟩
    · rintro ⟨i, hi, hx⟩
      have t : x = ⟨i.val, i.property⟩ := hx
      rw [t]
      exact mem_encode.mp ((hl i).mpr hi)
  rw [e]
  exact compact_list_union U (fun _ => compact_singleton _) l

open Foundations.FunctionSpace Foundations.RelationalFunctions

/-- Sólo se buscan preimágenes de los abiertos que ya están en la lista finita. -/
theorem lift_subcover {α : Type v} {β : Type (u+1)}
    (U : α → Set (El F)) (V : β → Set (El F))
    (p : ∀ j, ∃ i, U i = V j) {l : List β} (h : Subcover K V l) :
    ∃ m, Subcover K U m := by
  have lift (s : List β) : ∃ m : List α, ∀ j ∈ s, ∃ i ∈ m, U i = V j := by
    induction s with
    | nil => exact ⟨[], fun _ k => (List.not_mem_nil k).elim⟩
    | cons j s ih =>
      obtain ⟨i, hi⟩ := p j
      obtain ⟨m, hm⟩ := ih
      refine ⟨i :: m, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | t
      · exact ⟨i, List.mem_cons_self, hi⟩
      obtain ⟨a, ha, e⟩ := hm k t
      exact ⟨a, List.mem_cons_of_mem _ ha, e⟩
  obtain ⟨m, hm⟩ := lift l
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨j, hj, t⟩ := h x hx
  obtain ⟨i, hi, e⟩ := hm j hj
  exact ⟨i, hi, e.symm ▸ t⟩

/-- §18.1.4. Basta cuantificar sobre triples de conjuntos. Para una familia
arbitraria se usa el triple inclusión de su imagen en la potencia. -/
theorem compact_indexed_iff (em : ∀ p : Prop, p ∨ ¬p) :
    Compact K ↔ ∀ (I g : ZFSet.{u}) (h : IsIndexedSetFamily I F.S g),
      (∀ i, OpenSet (readFamily F h i)) → encode K ⊆ indexedUnion I F.S g →
      ∃ J : ZFSet.{u}, J ⊆ I ∧ FiniteSet J ∧
        ∀ x ∈ K, ∃ i : {i // i ∈ I}, i.val ∈ J ∧ x ∈ readFamily F h i := by
  refine ⟨fun hk _ _ => hk.indexed em, ?_⟩
  intro h α U ho hc
  let P : Set (El F) → Prop := fun A => ∃ i, U i = A
  let S := family P
  let g := functionOfRelation S (ZFSet.powerset F.S) (fun s t => t = s)
  have hg : IsIndexedSetFamily S F.S g := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    exact fun s hs => ⟨s, ⟨(ZFSet.mem_sep.mp hs).1, rfl⟩, fun _ t => t.2⟩
  have eq (j : {s // s ∈ S}) : encode (readFamily F hg j) = j.val :=
    part_eq hg j.property (functionOfRelation_value_iff.mpr
      ⟨j.property, (ZFSet.mem_sep.mp j.property).1, rfl⟩)
  have p (j : {s // s ∈ S}) : ∃ i, U i = readFamily F hg j := by
    apply (mem_family P).mp
    rw [eq]
    exact j.property
  have op (j : {s // s ∈ S}) : OpenSet (readFamily F hg j) := by
    obtain ⟨i, e⟩ := p j
    exact e ▸ ho i
  have cov : Covers K (readFamily F hg) := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    let j : {s // s ∈ S} := ⟨encode (U i), (mem_family P).mpr ⟨i, rfl⟩⟩
    have he : readFamily F hg j = U i := encode_injective (eq j)
    exact ⟨j, he.symm ▸ hi⟩
  obtain ⟨l, hl⟩ := (finite_subcover_iff em (readFamily F hg) (K := K)).mpr
    (h S g hg op ((indexed_covers hg).mp cov))
  exact lift_subcover U _ p hl

end

end TratadoAnalisis.Chapter18
