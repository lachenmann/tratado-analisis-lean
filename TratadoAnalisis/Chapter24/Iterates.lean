import TratadoAnalisis.Chapter24.Monomials

/-! §24.8. Derivadas sucesivas, evaluación en el centro y unicidad de los coeficientes. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

def iterateCoeffs (A : RealSeq F) : Nat → RealSeq F
  | 0 => A
  | n+1 => formalDeriv (iterateCoeffs A n)

theorem iterates_unique (s : Nat → RealSeq F) (h : s 0 = A)
    (k : ∀ n, s (n+1) = formalDeriv (s n)) : s = iterateCoeffs A := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih => rw [k, ih, iterateCoeffs]

open Foundations.FunctionTriple in
theorem formal_operator (F : OrderedFieldData.{u}) :
    IsFunctionTriple (sequences F) (sequences F) (onSequences (F := F) formalDeriv) :=
  operator_function (F := F) formalDeriv

theorem factorial_coefficient (A : RealSeq F) (k n : Nat) :
    iterateCoeffs A k n * facReal F n = A (n+k) * facReal F (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iterateCoeffs, formalDeriv, times_comm (num F _), times_assoc, ← fac_step, ih,
      show n+1+k = n+(k+1) by omega]

theorem iterated_formula (A : RealSeq F) (k n : Nat) :
    iterateCoeffs A k n = (facReal F (n+k) * invFac F n) * A (n+k) := by
  apply times_cancel (ne_of_gt (fac_positive F n))
  rw [factorial_coefficient, times_comm _ (A _), times_assoc, times_assoc, invFac_cancel, times_one]

theorem iterated_center (A : RealSeq F) (k : Nat) :
    iterateCoeffs A k 0 = facReal F k * A k := by
  rw [iterated_formula, Nat.zero_add, invFac_zero, times_one]

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem iterated_radius (A : RealSeq F) (k : Nat) (r : El F) :
    (FiniteRadius (iterateCoeffs A k) r ↔ FiniteRadius A r) ∧
    (InfiniteRadius (iterateCoeffs A k) ↔ InfiniteRadius A) ∧
    (InteriorRadius (iterateCoeffs A k) r ↔ InteriorRadius A r) := by
  induction k with
  | zero => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | succ k ih =>
    rw [iterateCoeffs, same_finite_radius em C, same_infinite_radius em C,
      derivative_interior em C]
    exact ih

include em C in
theorem iterated_uniform (hr : 0 ≤ r) (h : InteriorRadius A r)
    (k : Nat) (hd : ∀ p : Point D, mag (p.val-c) ≤ r) :
    UniformAbsolute (terms (iterateCoeffs A k) c D) ∧
    UniformSummable (terms (iterateCoeffs A k) c D) :=
  radial_uniform em C hr ((iterated_radius em C A k r).2.2.mpr h) hd

include em C in
theorem power_chain (A : RealSeq F) (c : El F) (ho : OpenSet D)
    (h : ∀ x ∈ D, InteriorRadius A (mag (x-c))) :
    ∃ f : FunSeq D, SmoothChain f ∧ ∀ k (p : Point D),
      SumsTo (term (iterateCoeffs A k) c p.val) (f k p) := by
  have inside (k : Nat) (x : El F) (hx : x ∈ D) :=
    (iterated_radius em C A k _).2.2.mpr (h x hx)
  have sub (k : Nat) := radial_convergence em C (inside k)
  let f : FunSeq D := fun k => restrictFun (powerSum em (iterateCoeffs A k) c) (sub k)
  have t (k : Nat) (p : Point D) : SumsTo (term (iterateCoeffs A k) c p.val) (f k p) :=
    powerSum_spec em _ c ⟨_, sub k p.property⟩
  exact ⟨f, fun k => power_deriv em C ho (inside k) (t k) (t (k+1)), t⟩

include em in
theorem recover_coefficients (A : RealSeq F) (p : Point D) (f : FunSeq D)
    (hf : ∀ k, SumsTo (term (iterateCoeffs A k) p.val p.val) (f k p)) (k : Nat) :
    f k p * invFac F k = A k := by
  rw [limit_unique em (hf k) (center_sum _ _), iterated_center, times_comm (facReal F k),
    times_assoc, times_comm (facReal F k), invFac_cancel, times_one]

include em in
theorem smooth_unique {f g : FunSeq D} (hf : SmoothChain f) (hg : SmoothChain g) (h : f 0 = g 0) :
    f = g := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih =>
    funext p
    have t := hf n p
    rw [ih] at t
    exact t.unique em (hg n p)

include em C in
theorem coefficients_unique (p : Point D) (ho : OpenSet D)
    (ha : ∀ x ∈ D, InteriorRadius A (mag (x-p.val)))
    (hb : ∀ x ∈ D, InteriorRadius B (mag (x-p.val)))
    (h : ∀ x ∈ D, ∃ y, SumsTo (term A p.val x) y ∧ SumsTo (term B p.val x) y) :
    A = B := by
  obtain ⟨f, k, u⟩ := power_chain em C A p.val ho ha
  obtain ⟨g, l, v⟩ := power_chain em C B p.val ho hb
  have e : f 0 = g 0 := by
    funext x
    obtain ⟨y, t, s⟩ := h _ x.property
    exact (limit_unique em (u 0 x) t).trans (limit_unique em s (v 0 x))
  have eq := smooth_unique em k l e
  funext n
  rw [← recover_coefficients em A p f (fun i => u i p) n,
    ← recover_coefficients em B p g (fun i => v i p) n, eq]

include em in
theorem taylor_partial (p : Point D) (f : FunSeq D)
    (hf : ∀ k, SumsTo (term (iterateCoeffs A k) p.val p.val) (f k p)) (n : Nat) :
    taylorPolynomial f p n = partialSums (terms A p.val Set.univ) n := by
  funext x
  unfold taylorPolynomial taylorPiece
  simp only [recover_coefficients em A p f hf]
  rfl

end

end TratadoAnalisis.Chapter24
