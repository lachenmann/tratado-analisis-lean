import TratadoAnalisis.Chapter17.Algebra

/-! §§17.6.3–5. Radios comunes para todos los pares del dominio.
El producto usa dos cotas globales y el recíproco una separación uniforme
del cero que sólo se exige en el dominio del recíproco. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {f g : RFun D} {K : El F}

/-- El denominador K+1 es positivo incluso si la cota K es cero. -/
def enlarged (hK : 0 ≤ K) : Rad F :=
  ⟨K + 1, lt_of_le_of_lt hK (lt_plus _ (pos_one F))⟩

theorem uniform_of_lipschitz (hK : 0 ≤ K)
    (hk : ∀ x y : Point D, mag (f x - f y) ≤ K * mag (x.val - y.val)) : Uniform f := by
  intro ε
  refine ⟨dividedRadius ε (enlarged hK), fun x y k => ?_⟩
  exact lt_of_le_of_lt (hk x y) (scaled_error (K := enlarged hK) (ε := ε)
    (lt_plus K (pos_one F)).le k (mag_pos _))

theorem uniform_const (D : Set (El F)) (c : El F) : Uniform (constFun D c) := by
  apply uniform_of_lipschitz (K := 0) le_rfl
  intro x y
  rw [constFun, constFun, sub_same, mag_zero, zero_times]

theorem uniform_inclusion (D : Set (El F)) : Uniform (inclusion D) := by
  apply uniform_of_lipschitz (pos_one F).le
  intro x y
  rw [one_times]
  exact le_rfl

theorem Uniform.add (hf : Uniform f) (hg : Uniform g) : Uniform (addFun f g) := by
  intro ε
  obtain ⟨r, hr⟩ := hf (halfRadius ε)
  obtain ⟨s, hs⟩ := hg (halfRadius ε)
  obtain ⟨δ, p, q⟩ := common_radius r s
  exact ⟨δ, fun x y k => add_close (hr x y (smaller_ball p k)) (hs x y (smaller_ball q k))⟩

theorem Uniform.scale (hf : Uniform f) (c : El F) : Uniform (scaleFun c f) := by
  intro ε
  let A := enlarged (mag_pos c)
  obtain ⟨δ, t⟩ := hf (dividedRadius ε A)
  refine ⟨δ, fun x y k => ?_⟩
  change mag (c * f x - c * f y) < ε.val
  rw [← times_minus, mag_mul]
  exact scaled_error (K := A) (ε := ε) (lt_plus _ (pos_one F)).le (t x y k) (mag_pos _)

theorem Uniform.neg (hf : Uniform f) : Uniform (D := D) (fun x => -f x) := by
  rw [← neg_scale]
  exact hf.scale _

theorem Uniform.sub (hf : Uniform f) (hg : Uniform g) : Uniform (subFun f g) :=
  hf.add hg.neg

theorem Uniform.absolute (hf : Uniform f) : Uniform (absFun f) := by
  intro ε
  obtain ⟨r, hr⟩ := hf ε
  exact ⟨r, fun x y h => lt_of_le_of_lt (reverse_triangle (f x) (f y)) (hr x y h)⟩

theorem Uniform.mul (hf : Uniform f) (hg : Uniform g) (bf : BoundedFun f) (bg : BoundedFun g) :
    Uniform (mulFun f g) := by
  obtain ⟨A, p, u⟩ := bf
  obtain ⟨B, q, v⟩ := bg
  intro ε
  obtain ⟨r, hr⟩ := hf (dividedRadius (halfRadius ε) (enlarged q))
  obtain ⟨s, hs⟩ := hg (dividedRadius (halfRadius ε) (enlarged p))
  obtain ⟨δ, l, t⟩ := common_radius r s
  refine ⟨δ, fun x y k => ?_⟩
  exact mul_close (A := enlarged p) (B := enlarged q)
    (le_trans (u y) (lt_plus A (pos_one F)).le) (le_trans (v x) (lt_plus B (pos_one F)).le)
    (hr x y (smaller_ball l k)) (hs x y (smaller_ball t k))

theorem Uniform.reciprocal (hg : Uniform g) (sep : Separated g) : Uniform (reciprocalFun g) := by
  obtain ⟨m, p, t⟩ := sep
  let A : Rad F := ⟨m, p⟩
  intro ε
  obtain ⟨δ, h⟩ := (hg.restrict (nonzero_sub g)) (inverseTolerance ε A A)
  exact ⟨δ, fun x y k => reciprocal_close (A := A) (B := A)
    (nonzero_value g x) (nonzero_value g y) (t x) (t y) (h x y k)⟩

theorem Separated.bounded_reciprocal (sep : Separated g) : BoundedFun (reciprocalFun g) := by
  obtain ⟨m, p, t⟩ := sep
  refine ⟨_, (recip_pos p).le, fun x => ?_⟩
  apply (Chapter12.scale _ _ p).mp
  rw [inv_times]
  have k := mul_left (t x) (mag_pos (reciprocalFun g x))
  rwa [← mag_mul, reciprocal_value, mag_one] at k

theorem Uniform.quotient (hf : Uniform f) (hg : Uniform g) (bf : BoundedFun f)
    (sep : Separated g) : Uniform (quotientFun f g) :=
  (hf.restrict (nonzero_sub g)).mul (hg.reciprocal sep)
    (bf.restrict (nonzero_sub g)) sep.bounded_reciprocal

theorem Uniform.compose_all {v : RFun E} (hf : Uniform f) (hv : Uniform v) (k : ∀ x, f x ∈ E) :
    Uniform (D := D) (fun x => v ⟨_, k x⟩) := by
  intro ε
  obtain ⟨η, t⟩ := hv ε
  obtain ⟨δ, h⟩ := hf η
  exact ⟨δ, fun x y b => t ⟨_, k x⟩ ⟨_, k y⟩ (h x y b)⟩

theorem Uniform.compose {v : RFun E} (hf : Uniform f) (hv : Uniform v) :
    Uniform (composeFun v f) :=
  (hf.restrict (effective_sub f E)).compose_all hv (inner_mem f E)

end

end TratadoAnalisis.Chapter17
