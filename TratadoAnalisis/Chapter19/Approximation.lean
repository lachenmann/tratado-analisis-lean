import TratadoAnalisis.Chapter19.Algebra

/-! §§19.1–3. Grafo de la secante, cota lineal y error de primer orden. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple

theorem slope_graph (f : RFun D) (p : Point D) :
    IsFunctionTriple (encode (puncture p)) F.S (funTriple (slope f p)) ∧
    ∀ (z : Point (puncture p)) (t : El F),
      FunctionValue (encode (puncture p)) F.S (funTriple (slope f p)) z.val.val t.val ↔
        (z.val-p.val)*t = f ⟨_,z.property.1⟩ - f p := by
  refine ⟨funTriple_function _, fun z t => ?_⟩
  rw [← slope_eq]
  refine ⟨fun h => El.ext (functionValue_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr (funTriple_function _))
    (mem_encode.mpr z.property) (funTriple_value _ z) h), ?_⟩
  rintro rfl
  exact funTriple_value _ z

def linearization (f : RFun D) (p : Point D) (L : El F) : RFun D :=
  fun z => f p + L*(z.val-p.val)

def residual (f : RFun D) (p : Point D) (L : El F) := subFun f (linearization f p L)

def FirstOrder (f : RFun D) (p : Point D) (L : El F) :=
  p.val ∈ derived D ∧ ∀ ε : Rad F, Near D p.val
    (fun z => mag (residual f p L z) < ε.val * mag (z.val - p.val))

variable {p : Point D} {f : RFun D}

theorem residual_center : residual f p L p = 0 := by
  unfold residual subFun linearization
  rw [sub_same, times_zero, plus_zero, sub_same]

theorem residual_slope (z : Point (puncture p)) :
    residual f p L ⟨_,z.property.1⟩ = (slope f p z - L)*(z.val-p.val) := by
  rw [times_comm, times_minus, slope_spec, times_comm _ L]
  change f ⟨_,z.property.1⟩ - (f p + L*(z.val-p.val)) = _
  apply plus_cancel (z := f p + L*(z.val-p.val))
  rw [minus_plus, plus_comm (f p), ← plus_assoc, minus_plus, minus_plus]

theorem first_order_iff : FirstOrder f p L ↔ Deriv f p L := by
  rw [deriv_iff]
  have eq (ε : Rad F) (z : Point (puncture p)) :
      mag (residual f p L ⟨_,z.property.1⟩) < ε.val * mag (z.val-p.val) ↔
        slope f p z ∈ ball L ε := by
    rw [residual_slope, mag_mul, scale_lt _ _ (dist_pos (show z.val ≠ p.val from z.property.2))]
    rfl
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun ε => ?_⟩
    obtain ⟨r, t⟩ := h ε
    exact ⟨r, fun z b => (eq ε z).mp (t ⟨_,z.property.1⟩ z.property.2 b)⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun ε => ?_⟩
    obtain ⟨r, t⟩ := h ε
    exact ⟨r, fun z ne b => (eq ε ⟨_,z.property,ne⟩).mpr (t _ b)⟩

theorem FirstOrder.unique (em : ∀ P : Prop, P ∨ ¬P)
    (h : FirstOrder f p L) (k : FirstOrder f p M) : L = M :=
  (first_order_iff.mp h).unique em (first_order_iff.mp k)

theorem Deriv.local_bound (em : ∀ P : Prop, P ∨ ¬P) (h : Deriv f p L) :
    ∃ r : Rad F, ∀ z : Point D, z.val ∈ ball p.val r →
      mag (f z - f p) ≤ (mag L + 1) * mag (z.val-p.val) := by
  obtain ⟨hc, e, ht⟩ := h.factor em
  obtain ⟨r, t⟩ := hc.bounded
  rw [e] at t
  refine ⟨r, fun z b => ?_⟩
  rw [← ht, mag_mul, times_comm]
  exact mul_le_el (t z b).le (mag_pos _)

theorem affine_exact (m c : El F) (p z : Point D) :
    residual (fun t => m*t.val+c) p m z = 0 := by
  change (m*z.val+c) - (m*p.val+c + m*(z.val-p.val)) = 0
  rw [times_minus, plus_comm (m*p.val+c), ← plus_assoc, minus_plus, sub_same]

theorem square_residual (p z : Point D) :
    residual (fun t => t.val*t.val) p (p.val+p.val) z = (z.val-p.val)*(z.val-p.val) := by
  change z.val*z.val - (p.val*p.val + (p.val+p.val)*(z.val-p.val)) = _
  apply plus_cancel (z := p.val*p.val + (p.val+p.val)*(z.val-p.val))
  rw [minus_plus, plus_comm (p.val*p.val), ← plus_assoc, ← plus_times,
    ← plus_assoc (z.val-p.val) p.val p.val, minus_plus, times_comm (z.val+p.val), ← diff_squares,
    minus_plus]

end

end TratadoAnalisis.Chapter19
