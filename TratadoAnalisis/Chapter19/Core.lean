import TratadoAnalisis.Chapter18.Compactness

/-! §19.1. Pendientes sobre el dominio perforado y valor único de la derivada. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

def puncture (p : Point D) := D \ {p.val}

theorem puncture_sub (p : Point D) : puncture p ⊆ D := fun _ h => h.1

theorem puncture_acc (p : Point D) : p.val ∈ derived D ↔ p.val ∈ derived (puncture p) := by
  refine ⟨fun h => acc_iff.mpr fun r => ?_, fun h => derived_mono (puncture_sub p) h⟩
  obtain ⟨x, hx, ne, t⟩ := acc_iff.mp h r
  exact ⟨x, ⟨hx, ne⟩, ne, t⟩

theorem diff_ne (h : x ≠ y) : x - y ≠ 0 := by
  intro e
  have t := minus_plus x y
  rw [e, zero_plus] at t
  exact h t.symm

def slope (f : RFun D) (p : Point D) : RFun (puncture p) :=
  fun z => (f ⟨_, z.property.1⟩ - f p) * recip (z.val - p.val) (diff_ne z.property.2)

theorem slope_spec (f : RFun D) (p : Point D) (z : Point (puncture p)) :
    (z.val - p.val) * slope f p z = f ⟨_, z.property.1⟩ - f p := by
  rw [times_comm]
  exact div_cancel _ _

theorem slope_eq (f : RFun D) (p : Point D) (z : Point (puncture p)) {t : El F} :
    slope f p z = t ↔ (z.val - p.val) * t = f ⟨_, z.property.1⟩ - f p := by
  refine ⟨fun h => h ▸ slope_spec f p z, fun h => ?_⟩
  apply times_cancel (diff_ne (show z.val ≠ p.val from z.property.2))
  rw [times_comm, slope_spec, times_comm, h]

def Deriv (f : RFun D) (p : Point D) (L : El F) := HasLimit (slope f p) p.val L
def DifferentiableAt (f : RFun D) (p : Point D) := ∃ L, Deriv f p L

variable {f g : RFun D} {p : Point D}

theorem Deriv.acc (h : Deriv f p L) : p.val ∈ derived D := (puncture_acc p).mpr h.1

theorem Deriv.unique (em : ∀ p : Prop, p ∨ ¬p) (h : Deriv f p L) (k : Deriv f p M) :
    L = M := HasLimit.unique em h k

theorem deriv_iff : Deriv f p L ↔ p.val ∈ derived D ∧
    ∀ ε : Rad F, ∃ δ : Rad F, ∀ z : Point (puncture p),
      z.val ∈ ball p.val δ → slope f p z ∈ ball L ε := by
  constructor
  · intro h
    refine ⟨h.acc, fun ε => ?_⟩
    obtain ⟨δ, t⟩ := h.2 ε
    exact ⟨δ, fun z => t z z.property.2⟩
  · rintro ⟨ha, k⟩
    refine ⟨(puncture_acc p).mp ha, fun ε => ?_⟩
    obtain ⟨δ, t⟩ := k ε
    exact ⟨δ, fun z _ => t z⟩

theorem deriv_rule (em : ∀ p : Prop, p ∨ ¬p) (h : DifferentiableAt f p) :
    ∃! v, v ∈ F.S ∧ ∃ L, Deriv f p L ∧ L.val = v := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.val, ⟨L.mem, L, hL, rfl⟩, ?_⟩
  rintro _ ⟨_, M, hM, rfl⟩
  exact congrArg El.val (hM.unique em hL)

def derivative (em : ∀ p : Prop, p ∨ ¬p) (h : DifferentiableAt f p) :=
  out F _ (deriv_rule em h)

theorem derivative_spec (em : ∀ p : Prop, p ∨ ¬p) (h : DifferentiableAt f p) :
    Deriv f p (derivative em h) := by
  obtain ⟨L, t, e⟩ := (output_spec (deriv_rule em h)).2
  exact (show L = derivative em h from El.ext e) ▸ t

theorem Deriv.restrict (h : Deriv f p L) (sub : A ⊆ D) (hp : p.val ∈ A)
    (ha : p.val ∈ derived A) : Deriv (restrictFun f sub) ⟨p.val, hp⟩ L := by
  let q : Point A := ⟨p.val, hp⟩
  have k : puncture q ⊆ puncture p := fun _ t => ⟨sub t.1, t.2⟩
  exact HasLimit.restrict h k ((puncture_acc q).mp ha)

theorem Deriv.congr (h : Deriv f p L) (he : Near D p.val (fun z => f z = g z))
    (hp : f p = g p) : Deriv g p L := by
  obtain ⟨r, t⟩ := he
  refine HasLimit.congr h ⟨r, fun z ne b => ?_⟩
  change slope f p z = slope g p z
  unfold slope
  rw [hp, t ⟨_, z.property.1⟩ ne b]

theorem deriv_from_slope (ha : p.val ∈ derived D)
    (t : ∀ z : Point (puncture p), (z.val-p.val)*L = f ⟨_, z.property.1⟩ - f p) :
    Deriv f p L :=
  (limit_const _ ((puncture_acc p).mp ha) L).congr
    ⟨unitRad F, fun z _ _ => ((slope_eq f p z).mpr (t z)).symm⟩

theorem deriv_const (p : Point D) (ha : p.val ∈ derived D) (c : El F) :
    Deriv (constFun D c) p 0 := by
  apply deriv_from_slope ha
  intro z
  exact (times_zero _).trans (plus_neg c).symm

theorem deriv_inclusion (p : Point D) (ha : p.val ∈ derived D) :
    Deriv (inclusion D) p 1 :=
  deriv_from_slope ha fun _ => times_one _

end

end TratadoAnalisis.Chapter19
