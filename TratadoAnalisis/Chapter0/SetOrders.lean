import TratadoAnalisis.Foundations.SetRelations

/-! §0.7: órdenes y extremos en portadores conjuntistas arbitrarios. -/

namespace TratadoAnalisis.Chapter0.SetOrders

universe u

open TratadoAnalisis.Foundations.SetRelations

def IsPreorder (A R : ZFSet.{u}) : Prop :=
  IsRelation A A R ∧ RelReflexive A R ∧ RelTransitive A R

def IsPartialOrder (A R : ZFSet.{u}) : Prop :=
  IsPreorder A R ∧ RelAntisymmetric A R

def IsTotalOrder (A R : ZFSet.{u}) : Prop :=
  IsPartialOrder A R ∧ RelTotal A R

/-- §0.7.2: orden estricto asociado. -/
def Strict (R a b : ZFSet.{u}) : Prop := Relates R a b ∧ a ≠ b

def strictOrderGraph (A R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (Strict R) A A

theorem relates_strictOrderGraph_iff {A R a b : ZFSet.{u}} :
    Relates (strictOrderGraph A R) a b ↔ a ∈ A ∧ b ∈ A ∧ Strict R a b := by
  change ZFSet.pair a b ∈ ZFSet.pairSep (Strict R) A A ↔ _
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hp, hs⟩ := ZFSet.mem_pairSep.mp h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact ⟨hx, hy, hs⟩
  · rintro ⟨ha, hb, h⟩
    exact ZFSet.mem_pairSep.mpr ⟨a, ha, b, hb, rfl, h⟩

theorem strict_irrefl (R a : ZFSet.{u}) : ¬ Strict R a a :=
  fun h => h.2 rfl

theorem strict_trans {A R a b c : ZFSet.{u}} (hR : IsPartialOrder A R)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : Strict R a b) (hbc : Strict R b c) : Strict R a c := by
  refine ⟨hR.1.2.2 a ha b hb c hc hab.1 hbc.1, ?_⟩
  rintro rfl
  exact hab.2 (hR.2 _ ha _ hb hab.1 hbc.1)

theorem strict_trichotomy {A R a b : ZFSet.{u}} (hR : IsTotalOrder A R)
    (ha : a ∈ A) (hb : b ∈ A) (eqCases : a = b ∨ a ≠ b) :
    (Strict R a b ∨ a = b ∨ Strict R b a) ∧
    (Strict R a b → a ≠ b ∧ ¬ Strict R b a) ∧
    (a = b → ¬ Strict R b a) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases eqCases with h | h
    · exact Or.inr (Or.inl h)
    · rcases hR.2 a ha b hb with hab | hba
      · exact Or.inl ⟨hab, h⟩
      · exact Or.inr (Or.inr ⟨hba, fun h' => h h'.symm⟩)
  · intro hab
    exact ⟨hab.2, fun hba => hab.2 (hR.1.2 a ha b hb hab.1 hba.1)⟩
  · intro heq hba
    exact hba.2 heq.symm

def IsUpperBound (A R S u : ZFSet.{u}) : Prop :=
  u ∈ A ∧ ∀ s ∈ S, Relates R s u

def IsLowerBound (A R S l : ZFSet.{u}) : Prop :=
  l ∈ A ∧ ∀ s ∈ S, Relates R l s

def IsBoundedAbove (A R S : ZFSet.{u}) : Prop :=
  ∃ u, IsUpperBound A R S u

def IsBoundedBelow (A R S : ZFSet.{u}) : Prop :=
  ∃ l, IsLowerBound A R S l

def IsMaximum (R S m : ZFSet.{u}) : Prop :=
  m ∈ S ∧ ∀ s ∈ S, Relates R s m

def IsMinimum (R S n : ZFSet.{u}) : Prop :=
  n ∈ S ∧ ∀ s ∈ S, Relates R n s

theorem maximum_unique {A R S x y : ZFSet.{u}} (hR : IsPartialOrder A R)
    (hS : S ⊆ A) (hx : IsMaximum R S x) (hy : IsMaximum R S y) : x = y :=
  hR.2 x (hS hx.1) y (hS hy.1) (hy.2 x hx.1) (hx.2 y hy.1)

theorem minimum_unique {A R S x y : ZFSet.{u}} (hR : IsPartialOrder A R)
    (hS : S ⊆ A) (hx : IsMinimum R S x) (hy : IsMinimum R S y) : x = y :=
  hR.2 x (hS hx.1) y (hS hy.1) (hx.2 y hy.1) (hy.2 x hx.1)

def IsSupremum (A R S u : ZFSet.{u}) : Prop :=
  IsUpperBound A R S u ∧ ∀ v, IsUpperBound A R S v → Relates R u v

def IsInfimum (A R S l : ZFSet.{u}) : Prop :=
  IsLowerBound A R S l ∧ ∀ v, IsLowerBound A R S v → Relates R v l

theorem supremum_unique {A R S x y : ZFSet.{u}} (hR : IsPartialOrder A R)
    (hx : IsSupremum A R S x) (hy : IsSupremum A R S y) : x = y :=
  hR.2 x hx.1.1 y hy.1.1 (hx.2 y hy.1) (hy.2 x hx.1)

theorem infimum_unique {A R S x y : ZFSet.{u}} (hR : IsPartialOrder A R)
    (hx : IsInfimum A R S x) (hy : IsInfimum A R S y) : x = y :=
  hR.2 x hx.1.1 y hy.1.1 (hy.2 x hx.1) (hx.2 y hy.1)

/-- §0.7.9: la notación del supremo exige un testigo de existencia. -/
theorem supremum_exists_unique_of_exists {A R S : ZFSet.{u}} (hR : IsPartialOrder A R)
    (h : ∃ x, IsSupremum A R S x) : ∃! x, IsSupremum A R S x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx, fun _ hy => supremum_unique hR hy hx⟩

theorem infimum_exists_unique_of_exists {A R S : ZFSet.{u}} (hR : IsPartialOrder A R)
    (h : ∃ x, IsInfimum A R S x) : ∃! x, IsInfimum A R S x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx, fun _ hy => infimum_unique hR hy hx⟩

end TratadoAnalisis.Chapter0.SetOrders
