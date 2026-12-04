import TratadoAnalisis.Cauchy.SequentialCompleteness
namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Integers.Order RationalConvergence
open CauchyQuotient

private theorem add_cancel {x y z : CauchyQuotient.{u}} (h : x.add z = y.add z) : x = y := by
  have hh := congrArg (fun t : CauchyQuotient.{u} => t.add z.neg) h
  simpa only [add_assoc, add_neg, add_zero] using hh

private theorem add_lt_right {x y : CauchyQuotient.{u}} (h : x.lt y) (z : CauchyQuotient.{u}) :
    (x.add z).lt (y.add z) :=
  ⟨add_le_add_right h.1 z, fun he => h.2 (add_cancel he)⟩

private theorem le_lt {x y z : CauchyQuotient.{u}} (h : x.le y) (hh : y.lt z) : x.lt z := by
  refine ⟨le_trans h hh.1, ?_⟩
  intro e
  exact hh.2 (le_antisymm hh.1 (e ▸ h))

private theorem sub_add (x y : CauchyQuotient.{u}) : (x.sub y).add y = x := by
  rw [sub, add_assoc, neg_add, add_zero]

private theorem neg_sub (x y : CauchyQuotient.{u}) : (x.sub y).neg = y.sub x := by
  apply add_cancel (z := x.sub y)
  rw [neg_add]
  change zero = (y.add x.neg).add (x.add y.neg)
  rw [add_assoc, ← add_assoc x.neg x y.neg, neg_add, zero_add, add_neg]

private theorem not_le_lt {x y : CauchyQuotient.{u}} (h : x.lt y) : ¬ y.le x := by
  intro hh
  exact h.2 (le_antisymm h.1 hh)

private theorem lt_of_not_le (em : ∀ p : Prop, p ∨ ¬p) {x y : CauchyQuotient.{u}}
    (h : ¬ y.le x) : x.lt y := by
  rcases le_total em x y with hh | hh
  · exact ⟨hh, fun e => h (e ▸ le_refl x)⟩
  · exact (h hh).elim

private theorem pos_sub {x y : CauchyQuotient.{u}} (h : x.lt y) : zero.lt (y.sub x) := by
  have hh := add_lt_right h x.neg
  simpa only [add_neg, sub] using hh

private theorem near_above {x L c : CauchyQuotient.{u}}    (hn : WithinClassDistance x L (L.sub c)) : c.lt x := by
  obtain ⟨a, ha, he⟩ := hn
  have hh := le_lt ha.2.2 he
  rw [neg_sub] at hh
  have hh' := add_lt_right hh x
  rw [sub_add] at hh'
  have ht' := add_lt_right hh' c
  rw [add_comm (L.sub c) x, add_assoc, sub_add, add_comm x L] at ht'
  have ht'' := add_lt_right ht' L.neg
  have e1 : (L.add c).add L.neg = c := by
    rw [add_comm L c, add_assoc, add_neg, add_zero]
  have e2 : (L.add x).add L.neg = x := by
    rw [add_comm L x, add_assoc, add_neg, add_zero]
  rw [e1, e2] at ht''
  exact ht''




private theorem near_below {x L c : CauchyQuotient.{u}}
    (hn : WithinClassDistance x L (c.sub L)) : x.lt c := by
  obtain ⟨a, ha, he⟩ := hn
  have hh := add_lt_right (le_lt ha.2.1 he) L
  simpa only [sub_add] using hh

theorem converges_eventually_above {s : ZFSet.{u}} {L c : CauchyQuotient.{u}}
    (hs : ConvergesInQuotient s L) (hc : c.lt L) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ x : CauchyQuotient.{u}, CauchyRealSequenceValue s n x.val → c.lt x := by
  obtain ⟨N, hN, ht⟩ := hs.2 (L.sub c) (pos_sub hc)
  exact ⟨N, hN, fun n hn hNn x hx => near_above (ht n hn hNn x hx)⟩

theorem converges_eventually_below {s : ZFSet.{u}} {L c : CauchyQuotient.{u}}
    (hs : ConvergesInQuotient s L) (hc : L.lt c) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ x : CauchyQuotient.{u}, CauchyRealSequenceValue s n x.val → x.lt c := by
  obtain ⟨N, hN, ht⟩ := hs.2 (c.sub L) (pos_sub hc)
  exact ⟨N, hN, fun n hn hNn x hx => near_below (ht n hn hNn x hx)⟩

def IsUpperBound (A : ZFSet.{u}) (x : CauchyQuotient.{u}) : Prop :=
  ∀ y : CauchyQuotient.{u}, y.val ∈ A → y.le x

def IsSupremum (A : ZFSet.{u}) (L : CauchyQuotient.{u}) : Prop :=
  IsUpperBound A L ∧ ∀ c : CauchyQuotient.{u}, IsUpperBound A c → L.le c

theorem isUpperBound_mono {A : ZFSet.{u}} {x y : CauchyQuotient.{u}}
    (hx : IsUpperBound A x) (hxy : x.le y) : IsUpperBound A y :=
  fun z hz => le_trans (hx z hz) hxy

theorem isUpperBound_of_converges (em : ∀ p : Prop, p ∨ ¬p)
    {A s : ZFSet.{u}} {L : CauchyQuotient.{u}} (hs : ConvergesInQuotient s L)
    (hb : ∀ n : ZFSet.{u}, n ∈ omegaTA → ∀ x : CauchyQuotient.{u},
      CauchyRealSequenceValue s n x.val → IsUpperBound A x) : IsUpperBound A L := by
  intro y hy
  rcases em (y.le L) with h | h
  · exact h
  · have hLy := lt_of_not_le em h
    obtain ⟨N, hN, ht⟩ := converges_eventually_below hs hLy
    obtain ⟨v, ⟨hv, hvv⟩, _⟩ := cauchyRealSequenceValue_exists_unique hs.1 hN
    let x : CauchyQuotient.{u} := ⟨v, hv⟩
    exact (not_le_lt (ht N hN (natLE_refl_local hN) x hvv) (hb N hN x hvv y hy)).elim

theorem supremum_minimal_of_converges (em : ∀ p : Prop, p ∨ ¬p)
    {A s : ZFSet.{u}} {L : CauchyQuotient.{u}} (hs : ConvergesInQuotient s L)
    (hb : ∀ n : ZFSet.{u}, n ∈ omegaTA → ∀ x : CauchyQuotient.{u},
      CauchyRealSequenceValue s n x.val → ¬ IsUpperBound A x) :
    ∀ c : CauchyQuotient.{u}, IsUpperBound A c → L.le c := by
  intro c hc
  rcases em (L.le c) with h | h
  · exact h
  · have hcL := lt_of_not_le em h
    obtain ⟨N, hN, ht⟩ := converges_eventually_above hs hcL
    obtain ⟨v, ⟨hv, hvv⟩, _⟩ := cauchyRealSequenceValue_exists_unique hs.1 hN
    let x : CauchyQuotient.{u} := ⟨v, hv⟩
    exact (hb N hN x hvv (isUpperBound_mono hc (ht N hN (natLE_refl_local hN) x hvv).1)).elim

theorem isSupremum_of_common_boundary (em : ∀ p : Prop, p ∨ ¬p)
    {A lower upper : ZFSet.{u}} {L : CauchyQuotient.{u}}
    (hl : ConvergesInQuotient lower L) (hu : ConvergesInQuotient upper L)
    (hlb : ∀ n : ZFSet.{u}, n ∈ omegaTA → ∀ x : CauchyQuotient.{u},
      CauchyRealSequenceValue lower n x.val → ¬ IsUpperBound A x)
    (hub : ∀ n : ZFSet.{u}, n ∈ omegaTA → ∀ x : CauchyQuotient.{u},
      CauchyRealSequenceValue upper n x.val → IsUpperBound A x) : IsSupremum A L :=
  ⟨isUpperBound_of_converges em hu hub, supremum_minimal_of_converges em hl hlb⟩

end TratadoAnalisis.Cauchy
