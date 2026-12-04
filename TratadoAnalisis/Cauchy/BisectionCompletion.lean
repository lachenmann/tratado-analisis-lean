import TratadoAnalisis.Cauchy.Archimedean
import TratadoAnalisis.Cauchy.NestedIntervals
import TratadoAnalisis.Cauchy.SupremumBoundary

namespace TratadoAnalisis.Cauchy
universe u

/-- A propositional branch, realized by separation of its unique output. -/
def conditionalClass (em : ∀ p : Prop, p ∨ ¬p) (P : Prop)
    (x y : CauchyQuotient.{u}) : CauchyQuotient.{u} :=
  ⟨(ZFSet.sep (fun z => (P ∧ z = x.val) ∨ (¬ P ∧ z = y.val)) cauchyQuotientTA).sUnion, by
    have singleton {p : Prop} {v w : CauchyQuotient.{u}} (hp : p) :
        ZFSet.sep (fun z => (p ∧ z = v.val) ∨ (¬ p ∧ z = w.val)) cauchyQuotientTA = {v.val} := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        rcases (ZFSet.mem_sep.mp hz).2 with ⟨_, hz⟩ | ⟨hn, _⟩
        · exact ZFSet.mem_singleton.mpr hz
        · exact (hn hp).elim
      · intro hz
        obtain rfl := ZFSet.mem_singleton.mp hz
        exact ZFSet.mem_sep.mpr ⟨v.property, Or.inl ⟨hp, rfl⟩⟩
    rcases em P with hp | hp
    · rw [singleton hp, ZFSet.sUnion_singleton]
      exact x.property
    · have hset : ZFSet.sep (fun z => (P ∧ z = x.val) ∨ (¬ P ∧ z = y.val)) cauchyQuotientTA = {y.val} := by
        apply ZFSet.ext
        intro z
        constructor
        · intro hz
          rcases (ZFSet.mem_sep.mp hz).2 with ⟨h, _⟩ | ⟨_, hz⟩
          · exact (hp h).elim
          · exact ZFSet.mem_singleton.mpr hz
        · intro hz
          obtain rfl := ZFSet.mem_singleton.mp hz
          exact ZFSet.mem_sep.mpr ⟨y.property, Or.inr ⟨hp, rfl⟩⟩
      rw [hset, ZFSet.sUnion_singleton]
      exact y.property⟩

theorem conditionalClass_of_true (em : ∀ p : Prop, p ∨ ¬p) {P : Prop}
    (x y : CauchyQuotient.{u}) (hp : P) : conditionalClass em P x y = x := by
  apply Subtype.ext
  change (ZFSet.sep (fun z => (P ∧ z = x.val) ∨ (¬ P ∧ z = y.val)) cauchyQuotientTA).sUnion = x.val
  have hset : ZFSet.sep (fun z => (P ∧ z = x.val) ∨ (¬ P ∧ z = y.val)) cauchyQuotientTA = {x.val} := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      rcases (ZFSet.mem_sep.mp hz).2 with ⟨_, hz⟩ | ⟨hn, _⟩
      · exact ZFSet.mem_singleton.mpr hz
      · exact (hn hp).elim
    · intro hz
      obtain rfl := ZFSet.mem_singleton.mp hz
      exact ZFSet.mem_sep.mpr ⟨x.property, Or.inl ⟨hp, rfl⟩⟩
  rw [hset, ZFSet.sUnion_singleton]

theorem conditionalClass_of_false (em : ∀ p : Prop, p ∨ ¬p) {P : Prop}
    (x y : CauchyQuotient.{u}) (hp : ¬ P) : conditionalClass em P x y = y := by
  apply Subtype.ext
  change (ZFSet.sep (fun z => (P ∧ z = x.val) ∨ (¬ P ∧ z = y.val)) cauchyQuotientTA).sUnion = y.val
  have hset : ZFSet.sep (fun z => (P ∧ z = x.val) ∨ (¬ P ∧ z = y.val)) cauchyQuotientTA = {y.val} := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      rcases (ZFSet.mem_sep.mp hz).2 with ⟨h, _⟩ | ⟨_, hz⟩
      · exact (hp h).elim
      · exact ZFSet.mem_singleton.mpr hz
    · intro hz
      obtain rfl := ZFSet.mem_singleton.mp hz
      exact ZFSet.mem_sep.mpr ⟨y.property, Or.inr ⟨hp, rfl⟩⟩
  rw [hset, ZFSet.sUnion_singleton]


/-- The midpoint is computed in the existing ordered field. -/
def cauchyMidpoint (l r : CauchyQuotient.{u}) : CauchyQuotient.{u} := (l + r) * half

theorem cauchyMidpoint_between (em : ∀ p : Prop, p ∨ ¬p)
    {l r : CauchyQuotient.{u}} (h : l ≤ r) : l ≤ cauchyMidpoint l r ∧ cauchyMidpoint l r ≤ r := by
  have hp := _root_.mul_nonneg (_root_.sub_nonneg.mpr h) (half_positive em).1
  constructor
  · apply _root_.sub_nonneg.mp
    simpa only [cauchyMidpoint, midpoint_left_width] using hp
  · apply _root_.sub_nonneg.mp
    simpa only [cauchyMidpoint, midpoint_right_width] using hp

/-- The sole branch tests whether the midpoint is an upper bound. -/
def supremumBisectStep (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (p : CauchyQuotient.{u} × CauchyQuotient.{u}) : CauchyQuotient.{u} × CauchyQuotient.{u} :=
  let m := cauchyMidpoint p.1 p.2
  (conditionalClass em (IsUpperBound A m) p.1 m,
   conditionalClass em (IsUpperBound A m) m p.2)

/-- Recursion from the local member and local upper bound. -/
def supremumBisectState (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (a b : CauchyQuotient.{u}) : Nat → CauchyQuotient.{u} × CauchyQuotient.{u}
  | 0 => (a - 1, b)
  | n + 1 => supremumBisectStep em A (supremumBisectState em A a b n)

def supremumLower (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (a b : CauchyQuotient.{u}) (n : Nat) : CauchyQuotient.{u} :=
  (supremumBisectState em A a b n).1

def supremumUpper (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (a b : CauchyQuotient.{u}) (n : Nat) : CauchyQuotient.{u} :=
  (supremumBisectState em A a b n).2

theorem supremumBisectStep_spec (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    {l r : CauchyQuotient.{u}} (hl : ¬ IsUpperBound A l) (hr : IsUpperBound A r) (hlr : l ≤ r) :
    let p := supremumBisectStep em A (l,r)
    ¬ IsUpperBound A p.1 ∧ IsUpperBound A p.2 ∧ p.1 ≤ p.2 ∧
      l ≤ p.1 ∧ p.2 ≤ r ∧ p.2 - p.1 = (r-l)*half := by
  have hm := cauchyMidpoint_between em hlr
  rcases em (IsUpperBound A (cauchyMidpoint l r)) with h | h
  · simp only [supremumBisectStep, conditionalClass_of_true em _ _ h]
    exact ⟨hl, h, hm.1, le_rfl, hm.2, midpoint_left_width l r⟩
  · simp only [supremumBisectStep, conditionalClass_of_false em _ _ h]
    exact ⟨h, hr, hm.2, hm.1, le_rfl, midpoint_right_width l r⟩

theorem supremumBisect_invariants (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b) (n : Nat) :
    ¬ IsUpperBound A (supremumLower em A a b n) ∧
      IsUpperBound A (supremumUpper em A a b n) ∧
      supremumLower em A a b n ≤ supremumUpper em A a b n := by
  induction n with
  | zero =>
    change ¬ IsUpperBound A (a-1) ∧ IsUpperBound A b ∧ a-1 ≤ b
    have hlt : a-1 < a := sub_lt_self a zero_lt_one
    exact ⟨fun h => hlt.not_ge (h a ha), hb, le_trans hlt.le (hb a ha)⟩
  | succ n ih =>
    have h := supremumBisectStep_spec em ih.1 ih.2.1 ih.2.2
    exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem supremumBisect_nested_step (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b) (n : Nat) :
    supremumLower em A a b n ≤ supremumLower em A a b (n+1) ∧
      supremumUpper em A a b (n+1) ≤ supremumUpper em A a b n ∧
      supremumUpper em A a b (n+1) - supremumLower em A a b (n+1) =
        (supremumUpper em A a b n - supremumLower em A a b n) * half := by
  have hi := supremumBisect_invariants em a b ha hb n
  have h := supremumBisectStep_spec em hi.1 hi.2.1 hi.2.2
  exact h.2.2.2

theorem supremumBisect_width (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b) (n : Nat) :
    supremumUpper em A a b n - supremumLower em A a b n = (b-(a-1))*half^n := by
  induction n with
  | zero => simp only [supremumUpper, supremumLower, supremumBisectState, pow_zero, mul_one]
  | succ n ih =>
    rw [(supremumBisect_nested_step em a b ha hb n).2.2, ih, pow_succ]
    ring

theorem supremumLower_monotone (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b) :
    Monotone (supremumLower em A a b) := by
  intro n m h
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (supremumBisect_nested_step em a b ha hb m).1

theorem supremumUpper_antitone (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b) :
    Antitone (supremumUpper em A a b) := by
  intro n m h
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans (supremumBisect_nested_step em a b ha hb m).2.1 ih

/-- The lower and upper graphs are functions on the set theoretic naturals. -/
def supremumLowerSequence (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (a b : CauchyQuotient.{u}) : ZFSet.{u} := natSequence (supremumLower em A a b)

def supremumUpperSequence (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (a b : CauchyQuotient.{u}) : ZFSet.{u} := natSequence (supremumUpper em A a b)

theorem supremumBisect_common_boundary (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b) :
    ∃ L : CauchyQuotient.{u}, ConvergesInQuotient (supremumLowerSequence em A a b) L ∧
      ConvergesInQuotient (supremumUpperSequence em A a b) L := by
  apply nested_common_boundary em (supremumLower em A a b) (supremumUpper em A a b)
  · intro n
    exact (supremumBisect_invariants em a b ha hb n).2.2
  · intro n m h
    exact supremumLower_monotone em a b ha hb h
  · intro n m h
    exact supremumUpper_antitone em a b ha hb h
  · intro e he
    obtain ⟨N, hN⟩ := width_eventually_lt em (b-(a-1)) e he
    refine ⟨N, fun n hn => ?_⟩
    rw [supremumBisect_width em a b ha hb]
    exact hN n hn

theorem supremumLowerSequence_mem (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (a b : CauchyQuotient.{u}) : supremumLowerSequence em A a b ∈ cauchyRealSequences :=
  natSequence_mem _

theorem supremumUpperSequence_mem (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})
    (a b : CauchyQuotient.{u}) : supremumUpperSequence em A a b ∈ cauchyRealSequences :=
  natSequence_mem _

theorem supremumBisect_width_eventually_lt (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b)
    (e : CauchyQuotient.{u}) (he : 0 < e) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → supremumUpper em A a b n - supremumLower em A a b n < e := by
  obtain ⟨N, hN⟩ := width_eventually_lt em (b-(a-1)) e he
  refine ⟨N, fun n hn => ?_⟩
  rw [supremumBisect_width em a b ha hb]
  exact hN n hn

theorem supremum_exists_of_witnesses (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}}
    (a b : CauchyQuotient.{u}) (ha : a.val ∈ A) (hb : IsUpperBound A b) :
    ∃ L : CauchyQuotient.{u}, IsSupremum A L := by
  obtain ⟨L, hl, hu⟩ := supremumBisect_common_boundary em a b ha hb
  refine ⟨L, isSupremum_of_common_boundary em hl hu ?_ ?_⟩
  · intro n hn x hx
    obtain ⟨k, rfl⟩ := Naturals.ArithmeticBridge.exists_natEncode_eq_of_mem hn
    have he := (natSequence_value_iff _ k).mp hx
    rw [he]
    exact (supremumBisect_invariants em a b ha hb k).1
  · intro n hn x hx
    obtain ⟨k, rfl⟩ := Naturals.ArithmeticBridge.exists_natEncode_eq_of_mem hn
    have he := (natSequence_value_iff _ k).mp hx
    rw [he]
    exact (supremumBisect_invariants em a b ha hb k).2.1

/-- Least upper bounds for nonempty set theoretic subsets of the quotient. -/
def CauchySupremumProperty : Prop :=
  ∀ A : ZFSet.{u}, (∀ x : ZFSet.{u}, x ∈ A → x ∈ cauchyQuotientTA) →
    (∃ x : ZFSet.{u}, x ∈ A) → (∃ b : CauchyQuotient.{u}, IsUpperBound A b) →
    ∃ L : CauchyQuotient.{u}, IsSupremum A L

theorem cauchy_supremum_property (em : ∀ p : Prop, p ∨ ¬p) : CauchySupremumProperty.{u} := by
  intro A hA hne hbound
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hb⟩ := hbound
  exact supremum_exists_of_witnesses em ⟨x, hA x hx⟩ b hx hb

namespace CauchyQuotient
/-- Ordered field and least upper bound completeness (§10.5). -/
def CompleteOrderedFieldLaws : Prop := OrderedFieldLaws.{u} ∧ CauchySupremumProperty.{u}

theorem complete_ordered_field_package (em : ∀ p : Prop, p ∨ ¬p) : CompleteOrderedFieldLaws.{u} :=
  ⟨ordered_field_package em, cauchy_supremum_property em⟩
end CauchyQuotient

end TratadoAnalisis.Cauchy
