import TratadoAnalisis.Chapter14.Absolute
import TratadoAnalisis.Chapter17.Polynomials
import TratadoAnalisis.Chapter17.UniformAlgebra

/-! §17.6.8. Control simultáneo de la cota y la uniformidad de cada suma inicial. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

/-- Dos cotas reales del dominio, incluso si es vacío. -/
def BoundedDomain (D : Set (El F)) :=
  ∃ l u : El F, D ⊆ closedSegment l u

theorem bounded_inclusion_iff : BoundedDomain D ↔ BoundedFun (inclusion D) := by
  constructor
  · rintro ⟨l, u, h⟩
    have bigger : ∃ M, mag u ≤ M ∧ mag l ≤ M := by
      rcases comparable (mag u) (mag l) with t | t
      · exact ⟨_, t, le_rfl⟩
      · exact ⟨_, le_rfl, t⟩
    obtain ⟨M, p, q⟩ := bigger
    refine ⟨M, le_trans (mag_pos u) p, fun x => (mag_le _ _).mpr ?_⟩
    have hx := h x.property
    exact ⟨le_trans ((mag_le _ _).mp q).1 hx.1, le_trans hx.2 ((mag_le _ _).mp p).2⟩
  · rintro ⟨K, _, k⟩
    exact ⟨-K, K, fun x h => (mag_le x K).mp (k ⟨x, h⟩)⟩

variable {f g : RFun D}

theorem bounded_const (D : Set (El F)) (c : El F) : BoundedFun (constFun D c) :=
  ⟨mag c, mag_pos c, fun _ => le_rfl⟩

theorem BoundedFun.add (hf : BoundedFun f) (hg : BoundedFun g) :
    BoundedFun (addFun f g) := by
  obtain ⟨A, p, a⟩ := hf
  obtain ⟨B, q, b⟩ := hg
  exact ⟨A+B, le_trans p (add_bound A q),
    fun x => le_trans (mag_add _ _) (add_le_add_el (a x) (b x))⟩

theorem BoundedFun.mul (hf : BoundedFun f) (hg : BoundedFun g) :
    BoundedFun (mulFun f g) := by
  obtain ⟨A, p, a⟩ := hf
  obtain ⟨B, q, b⟩ := hg
  refine ⟨A*B, product_nn p q, fun x => ?_⟩
  change mag (f x * g x) ≤ A * B
  rw [mag_mul]
  exact product_le (a x) (b x) (mag_pos _) p

theorem BoundedFun.scale (h : BoundedFun f) (c : El F) : BoundedFun (scaleFun c f) :=
  (bounded_const D c).mul h

theorem BoundedFun.quotient (h : BoundedFun f) (k : Separated g) :
    BoundedFun (quotientFun f g) :=
  (h.restrict (nonzero_sub g)).mul k.bounded_reciprocal

theorem bounded_uniform_power (h : BoundedDomain D) (n : Nat) :
    BoundedFun (powerFun D n) ∧ Uniform (powerFun D n) := by
  have b := bounded_inclusion_iff.mp h
  induction n with
  | zero => exact ⟨bounded_const D 1, uniform_const D 1⟩
  | succ n ih =>
    exact ⟨ih.1.mul b, ih.2.mul (uniform_inclusion D) ih.1 b⟩

variable {m n : Nat}

/-- Una cota explícita por potencia, válida también para el exponente cero. -/
theorem power_bound (h : mag x ≤ M) (k : Nat) :
    mag (powers x k) ≤ powers (M+1) k := by
  rw [power_mag]
  exact power_le (mag_pos _) (le_trans h (lt_plus M (pos_one F)).le) k

/-- Cota de §17.6.8 con la misma suma inicial que define al polinomio. -/
theorem polynomial_bound (c : Coeffs F m) (h : mag x ≤ M) :
    mag (polynomial c ⟨x, trivial⟩) ≤
      sums (polyTerms (fun k hk => mag (c k hk)) (M+1)) m := by
  refine le_trans (finite_triangle (polyTerms c x) m) (sums_le ?_)
  intro k hk
  change mag (polyTerms c x k) ≤ polyTerms (fun i hi => mag (c i hi)) (M+1) k
  rw [poly_term c x hk, poly_term _ _ hk, mag_mul]
  exact mul_left (power_bound h k) (mag_pos _)

theorem bounded_uniform_prefix (h : BoundedDomain D) (c : Coeffs F m) (k : Nat) (p : k ≤ m) :
    BoundedFun (polyPrefix D c k) ∧ Uniform (polyPrefix D c k) := by
  induction k with
  | zero =>
    rw [poly_zero]
    exact ⟨bounded_const _ _, uniform_const _ _⟩
  | succ k ih =>
    rw [poly_step D c k p]
    obtain ⟨b, u⟩ := ih (Nat.le_of_succ_le p)
    obtain ⟨t, v⟩ := bounded_uniform_power h (k+1)
    exact ⟨b.add (t.scale _), u.add (v.scale _)⟩

theorem bounded_uniform_polynomial (h : BoundedDomain D) (c : Coeffs F m) :
    BoundedFun (restrictFun (polynomial c) (Set.subset_univ D)) ∧
    Uniform (restrictFun (polynomial c) (Set.subset_univ D)) :=
  bounded_uniform_prefix h c m le_rfl

/-- Sólo se pide separación donde el denominador restringido es no nulo. -/
theorem uniform_rational (h : BoundedDomain D) (c : Coeffs F m) (d : Coeffs F n)
    (sep : Separated (polyPrefix D d n)) :
    Uniform (quotientFun (polyPrefix D c m) (polyPrefix D d n)) := by
  obtain ⟨b, u⟩ := bounded_uniform_prefix h c m le_rfl
  exact u.quotient (bounded_uniform_prefix h d n le_rfl).2 b sep

theorem rational_domain (D : Set (El F)) (d : Coeffs F n) :
    nonzeroDomain (polyPrefix D d n) = D ∩ nonzeroDomain (polynomial d) := by
  apply Set.ext
  intro x
  exact ⟨fun ⟨hx, t⟩ => ⟨hx, trivial, t⟩, fun ⟨hx, _, t⟩ => ⟨hx, t⟩⟩

end

end TratadoAnalisis.Chapter17
