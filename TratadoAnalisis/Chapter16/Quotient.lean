import TratadoAnalisis.Chapter16.Algebra

/-! §§16.3.2, 16.3.5–6. Recíproco y cociente sobre su dominio efectivo. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a L M : El F} {f g : RFun D}

/-- La prueba de pertenencia proporciona un argumento de g y garantiza que
su valor es invertible. No se fija ningún valor para la división por cero. -/
def nonzeroDomain (g : RFun D) : Set (El F) :=
  {x | ∃ hx : x ∈ D, g ⟨x, hx⟩ ≠ 0}

theorem nonzero_sub (g : RFun D) : nonzeroDomain g ⊆ D :=
  fun _ t => t.elim fun hx _ => hx

theorem mem_nonzero {x : El F} (hx : x ∈ D) :
    x ∈ nonzeroDomain g ↔ g ⟨x, hx⟩ ≠ 0 :=
  ⟨fun t => t.elim fun _ k => k, fun k => ⟨hx, k⟩⟩

theorem nonzero_zero (D : Set (El F)) : nonzeroDomain (D := D) (fun _ => 0) = ∅ := by
  apply empty_by
  rintro _ ⟨_, k⟩
  exact k rfl

theorem nonzero_value (g : RFun D) (x : Point (nonzeroDomain g)) :
    restrictFun g (nonzero_sub g) x ≠ 0 :=
  (mem_nonzero (g := g) (nonzero_sub g x.property)).mp x.property

def reciprocalFun (g : RFun D) : RFun (nonzeroDomain g) := fun x =>
  recip (restrictFun g (nonzero_sub g) x) (nonzero_value g x)

def quotientFun (f g : RFun D) : RFun (nonzeroDomain g) :=
  mulFun (restrictFun f (nonzero_sub g)) (reciprocalFun g)

theorem reciprocal_value (g : RFun D) (x : Point (nonzeroDomain g)) :
    reciprocalFun g x * restrictFun g (nonzero_sub g) x = 1 :=
  inv_times (nonzero_value g x)

theorem quotient_value (f g : RFun D) (x : Point (nonzeroDomain g)) :
    quotientFun f g x * restrictFun g (nonzero_sub g) x = restrictFun f (nonzero_sub g) x :=
  div_cancel _ (nonzero_value g x)

theorem reciprocal_unique {k : RFun (nonzeroDomain g)}
    (t : ∀ x, k x * restrictFun g (nonzero_sub g) x = 1) : k = reciprocalFun g :=
  funext fun x => times_cancel (nonzero_value g x) ((t x).trans (reciprocal_value g x).symm)

theorem quotient_unique {k : RFun (nonzeroDomain g)}
    (t : ∀ x, k x * restrictFun g (nonzero_sub g) x = restrictFun f (nonzero_sub g) x) :
    k = quotientFun f g :=
  funext fun x => times_cancel (nonzero_value g x) ((t x).trans (quotient_value f g x).symm)

theorem HasLimit.separated (hg : HasLimit g a M) (m : M ≠ 0) :
    0 < half (mag M) ∧ Near D a (fun x => half (mag M) < mag (g x)) :=
  ⟨half_pos (mag_strict m), hg.absolute.above (half_lt (mag_strict m))⟩

theorem HasLimit.nonzero (hg : HasLimit g a M) (m : M ≠ 0) :
    Near D a (fun x => g x ≠ 0) := by
  obtain ⟨p, t⟩ := hg.separated m
  apply t.mono
  intro x k e
  rw [e, mag_zero] at k
  exact lt_asymm p k

theorem HasLimit.near_nonzeroDomain (hg : HasLimit g a M) (m : M ≠ 0) :
    Near D a (fun x => x.val ∈ nonzeroDomain g) :=
  (hg.nonzero m).mono fun x t => ⟨x.property, t⟩

theorem HasLimit.acc_nonzero (hg : HasLimit g a M) (m : M ≠ 0) :
    a ∈ derived (nonzeroDomain g) := by
  apply acc_iff.mpr
  intro r
  have b : Near D a (fun x => x.val ≠ a ∧ x.val ∈ ball a r) := ⟨r, fun _ l t => ⟨l, t⟩⟩
  obtain ⟨x, p, k⟩ := ((hg.near_nonzeroDomain m).and b).witness hg.1
  exact ⟨x.val, p, k⟩

/-- Identidad de errores tras eliminar ambos denominadores. -/
theorem reciprocal_error {x y : El F} (hx : x ≠ 0) (hy : y ≠ 0) :
    mag (recip x hx - recip y hy) * (mag x * mag y) = mag (x - y) := by
  have e : (recip x hx - recip y hy) * (x*y) = y - x := by
    rw [times_comm, times_minus, times_swap x y, times_recip, one_times,
      times_assoc, times_recip, times_one]
  rw [← mag_mul x y, ← mag_mul, e, dist_symm]

theorem HasLimit.reciprocal (hg : HasLimit g a M) (m : M ≠ 0) :
    HasLimit (reciprocalFun g) a (recip M m) := by
  have ha := hg.acc_nonzero m
  have t := hg.restrict (nonzero_sub g) ha
  obtain ⟨p, k⟩ := t.separated m
  refine ⟨ha, fun ε => ?_⟩
  let δ : Rad F := ⟨ε.val * (half (mag M) * mag M), mul_pos_el ε.property
    (mul_pos_el p (mag_strict m))⟩
  apply (k.and (t.2 δ)).mono
  intro x s
  let y := restrictFun g (nonzero_sub g) x
  have hy : y ≠ 0 := nonzero_value g x
  change mag (recip y hy - recip M m) < ε.val
  apply (scale_lt _ _ (mul_pos_el (mag_strict hy) (mag_strict m))).mp
  rw [reciprocal_error]
  have l : mag (y - M) < ε.val * (half (mag M) * mag M) := s.2
  exact lt_of_lt_of_le l (mul_left (mul_le_el s.1.le (mag_pos M)) ε.property.le)

theorem HasLimit.quotient (hf : HasLimit f a L) (hg : HasLimit g a M) (m : M ≠ 0) :
    HasLimit (quotientFun f g) a (L * recip M m) :=
  (hf.restrict (nonzero_sub g) (hg.acc_nonzero m)).mul (hg.reciprocal m)

end

end TratadoAnalisis.Chapter16
