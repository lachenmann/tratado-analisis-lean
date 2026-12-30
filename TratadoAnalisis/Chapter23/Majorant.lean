import TratadoAnalisis.Chapter23.Series

/-! §23.7. Bloques, criterio M de Weierstrass y cota efectiva del resto. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

variable {s : FunSeq D} {M : RealSeq F} {f : RFun D} {B : El F}

def PointwiseAbsolute (s : FunSeq D) := PointwiseSummable (magnitudes s)
def UniformAbsolute (s : FunSeq D) := UniformSummable (magnitudes s)

theorem block_absolute (s : FunSeq D) (x : Point D) {n m : Nat} (h : n ≤ m) :
    mag (functionBlock s n m x) ≤ functionBlock (magnitudes s) n m x :=
  block_triangle (atPoint s x) h

theorem block_majorant (h : ∀ n x, mag (s n x) ≤ M n) (x : Point D) {n m : Nat}
    (k : n ≤ m) : 0 ≤ functionBlock (magnitudes s) n m x ∧
    functionBlock (magnitudes s) n m x ≤ block M n m :=
  ⟨block_nn (magnitudes_nn (atPoint s x)) k,
    blocks_le (a := atPoint (magnitudes s) x) k (fun i _ _ => h i x)⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem PointwiseAbsolute.summable (h : PointwiseAbsolute s) : PointwiseSummable s :=
  (pointwise_series em).mpr fun x => absolute_summable em C ((pointwise_series em).mp h x)

include em C in
theorem UniformAbsolute.summable (h : UniformAbsolute s) : UniformSummable s := by
  apply (uniform_series_cauchy em C).mpr
  intro ε e
  obtain ⟨N, k⟩ := UniformSummable.blocks h ε e
  exact ⟨N, fun n m hn hm x => lt_of_le_of_lt
    (le_trans (block_absolute s x hm.le) (sides _).2) (k n m hn hm x)⟩

include em C in
theorem weierstrass_test (hm : Nonneg M) (hs : Summable M) (h : ∀ n x, mag (s n x) ≤ M n) :
    UniformAbsolute s ∧ UniformSummable s := by
  suffices t : UniformAbsolute s from ⟨t, t.summable em C⟩
  apply (uniform_series_cauchy em C).mpr
  intro ε e
  obtain ⟨N, k⟩ := small_blocks hs ε e
  refine ⟨N, fun n m hn hnm x => ?_⟩
  obtain ⟨p, q⟩ := block_majorant h x hnm.le
  have v := k n m hn hnm
  rw [mag_of_nonneg (block_nn hm hnm.le)] at v
  rw [mag_of_nonneg p]
  exact lt_of_le_of_lt q v

include em in
theorem series_remainder (h : ∀ n x, mag (s n x) ≤ M n)
    (hs : SumsTo M B) (hf : Pointwise (partialSums s) f) (n : Nat) (x : Point D) :
    mag (f x - partialSums s n x) ≤ B - sums M n := by
  apply limit_order em (((hf x).sub (tends_constant (partialSums s n x))).absolute)
    (Tends.sub hs (tends_constant (sums M n)))
  exact ⟨n, fun _ k => le_trans (block_absolute s x k) (block_majorant h x k).2⟩

include em in
theorem majorant_remainder (hm : Nonneg M) (hs : SumsTo M B) :
    (∀ n, 0 ≤ B - sums M n) ∧ (fun n => B - sums M n) ⟶ᵣ 0 := by
  constructor
  · intro n
    exact (sub_nonneg_iff _ _).mpr
      (limit_order em (tends_constant (sums M n)) hs ⟨n, fun _ k => rising_sums hm k⟩)
  · have t := (tends_constant B).sub hs
    rw [sub_same] at t
    exact t

include em C in
theorem dominated_cont (hm : Nonneg M) (hs : Summable M) (h : ∀ n x, mag (s n x) ≤ M n)
    (hc : ∀ n, Cont (s n)) : ∃ f, UniformLimit (partialSums s) f ∧ Cont f := by
  obtain ⟨f, k⟩ := (weierstrass_test em C hm hs h).2
  exact ⟨f, k, k.cont (partial_cont hc)⟩

end

end TratadoAnalisis.Chapter23
