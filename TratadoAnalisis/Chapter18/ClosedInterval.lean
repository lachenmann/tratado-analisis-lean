import TratadoAnalisis.Chapter18.Core

/-! §18.2. El supremo de los extremos cubiertos finitamente y la extensión
de una cubierta por un abierto con índice excepcional. -/

namespace TratadoAnalisis.Chapter18

universe u v

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17
open AbstractCompleteness.Manual0008

noncomputable section

variable {F : OrderedFieldData.{u}} {K A : Set (El F)} {a b c t : El F}

/-- La completitud se aplica a la parte obtenida por separación en el portador. -/
theorem exists_sup (C : Complete F) (ha : a ∈ A) (hb : ∀ x ∈ A, x ≤ b) :
    ∃ c : El F, (∀ x ∈ A, x ≤ c) ∧ ∀ d : El F, (∀ x ∈ A, x ≤ d) → c ≤ d := by
  have ne : encode A ≠ ∅ := by
    intro e
    have h := mem_encode.mpr ha
    rw [e] at h
    exact ZFSet.notMem_empty _ h
  have bound (d : El F) (h : ∀ x ∈ A, x ≤ d) : IsUpperBound F.S (encode A) F.ord d.val := by
    refine ⟨d.mem, fun v hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (ZFSet.mem_sep.mp hv).2
    exact h x hx
  obtain ⟨s, hs⟩ := C.2 _ (encoded_sub A) ne ⟨b.val, bound b hb⟩
  exact ⟨⟨s, hs.1.1⟩, fun x hx => hs.1.2 _ (mem_encode.mpr hx),
    fun d hd => hs.2 _ (bound d hd)⟩

theorem approach_sup (em : ∀ p : Prop, p ∨ ¬p)
    (h : ∀ d : El F, (∀ x ∈ A, x ≤ d) → c ≤ d) (ht : t < c) :
    ∃ x ∈ A, t < x := by
  rcases em (∃ x ∈ A, t < x) with k | k
  · exact k
  exact (not_lt_of_ge (h t fun x hx => le_of_no_lt em fun l => k ⟨x, hx, l⟩) ht).elim

/-- §18.2.1. Se añade un único índice para cubrir todos los extremos
entre el supremo y el borde derecho de una bola que lo contiene. -/
theorem compact_interval (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a ≤ b) :
    Compact (closedSegment a b) := by
  intro I U ho hc
  let S : Set (El F) := {x | x ∈ closedSegment a b ∧ ∃ l, Subcover (closedSegment a x) U l}
  have ha : a ∈ S := by
    obtain ⟨i, hi⟩ := hc a ⟨le_rfl, hab⟩
    refine ⟨⟨le_rfl, hab⟩, [i], fun x hx => ⟨i, List.mem_cons_self, ?_⟩⟩
    exact (le_antisymm hx.1 hx.2) ▸ hi
  have hb : ∀ x ∈ S, x ≤ b := fun _ h => h.1.2
  obtain ⟨s, hu, hl⟩ := exists_sup C ha hb
  have hs : s ∈ closedSegment a b := ⟨hu a ha, hl b hb⟩
  obtain ⟨i, hi⟩ := hc s hs
  obtain ⟨r, hr⟩ := ho i s hi
  obtain ⟨y, hy, hleft⟩ := approach_sup em hl (sub_small s r.property)
  obtain ⟨l, hcov⟩ := hy.2
  have extend (d : El F) (hd : d < s + r.val) : Subcover (closedSegment a d) U (i :: l) := by
    intro z hz
    rcases comparable z y with h | h
    · obtain ⟨j, hj, k⟩ := hcov z ⟨hz.1, h⟩
      exact ⟨j, List.mem_cons_of_mem _ hj, k⟩
    · exact ⟨i, List.mem_cons_self,
        hr (mem_ball.mpr ⟨lt_of_lt_of_le hleft h, lt_of_le_of_lt hz.2 hd⟩)⟩
  rcases em (b < s + r.val) with h | h
  · exact ⟨_, extend b h⟩
  obtain ⟨d, hsd, hd⟩ := between_el (lt_plus s r.property)
  have hdb := le_trans hd.le (le_of_no_lt em h)
  have hdS : d ∈ S := ⟨⟨le_trans hs.1 hsd.le, hdb⟩, _, extend d hd⟩
  exact (not_lt_of_ge (hu d hdS) hsd).elim

/-- §18.2.2. El índice `none` distingue el abierto suplementario incluso
cuando ese mismo abierto ya aparece en la familia original. -/
theorem Compact.relativeClosed (em : ∀ p : Prop, p ∨ ¬p)
    (h : Compact K) (ha : RelativeClosed K A) : Compact A := by
  obtain ⟨B, hB, rfl⟩ := (relative_closed_iff em).mp ha
  intro I U ho hc
  let V : Option I → Set (El F)
    | none => Bᶜ
    | some i => U i
  have op : ∀ j, OpenSet (V j) := by
    rintro (_ | i)
    · exact hB
    · exact ho i
  have cov : Covers K V := by
    intro x hx
    rcases em (x ∈ B) with k | k
    · obtain ⟨i, hi⟩ := hc x ⟨hx, k⟩
      exact ⟨some i, hi⟩
    · exact ⟨none, k⟩
  obtain ⟨l, hl⟩ := h V op cov
  refine ⟨l.filterMap id, fun x hx => ?_⟩
  obtain ⟨(_ | i), hi, hv⟩ := hl x hx.1
  · exact (hv hx.2).elim
  · exact ⟨i, List.mem_filterMap.mpr ⟨some i, hi, rfl⟩, hv⟩

theorem Compact.inter_closed (em : ∀ p : Prop, p ∨ ¬p)
    (h : Compact K) (ha : ClosedSet A) : Compact (K ∩ A) :=
  h.relativeClosed em ((relative_closed_iff em).mpr ⟨A, ha, rfl⟩)

/-- §18.2.3. También si el extremo derecho precede al izquierdo. -/
theorem compact_closedSegment (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (a b : El F) :
    Compact (closedSegment a b) := by
  rcases em (a ≤ b) with h | h
  · exact compact_interval em C h
  have e : closedSegment a b = ∅ := empty_by fun _ k => h (le_trans k.1 k.2)
  rw [e]
  intro I U ho hc
  exact compact_empty U ho hc

theorem compact_segment_union (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    {I : Type v} (a b : I → El F) (l : List I) :
    Compact {x | ∃ i ∈ l, x ∈ closedSegment (a i) (b i)} :=
  compact_list_union (fun i => closedSegment (a i) (b i))
    (fun i => compact_closedSegment em C (a i) (b i)) l

end

end TratadoAnalisis.Chapter18
