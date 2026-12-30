import TratadoAnalisis.Chapter19.Core

/-! §§19.2, 19.4 y 19.6.1. Factorización continua del incremento. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable {f g : RFun D} {p : Point D}

def Factor (f : RFun D) (p : Point D) (L : El F) (q : RFun D) :=
  ContAt q p ∧ q p = L ∧ ∀ z : Point D, (z.val - p.val) * q z = f z - f p

theorem Factor.deriv {q : RFun D} (t : Factor f p L q) (ha : p.val ∈ derived D) :
    Deriv f p L := by
  have k := t.1.limit ha
  rw [t.2.1] at k
  refine (k.restrict (puncture_sub p) ((puncture_acc p).mp ha)).congr ?_
  exact ⟨unitRad F, fun z _ _ => ((slope_eq f p z).mpr (t.2.2 ⟨_, z.property.1⟩)).symm⟩

variable (em : ∀ P : Prop, P ∨ ¬P)
include em

theorem factor_rule (f : RFun D) (p : Point D) (L : El F) (z : Point D) :
    ∃! v, v ∈ F.S ∧ ∃ t : El F, t.val = v ∧
      (z = p → t = L) ∧ (z.val - p.val)*t = f z - f p := by
  rcases em (z.val = p.val) with he | ne
  · have e : z = p := Subtype.ext he
    subst z
    refine ⟨L.val, ⟨L.mem, L, rfl, fun _ => rfl, ?_⟩, ?_⟩
    · rw [sub_same, sub_same, zero_times]
    · rintro _ ⟨_, t, rfl, h, _⟩
      exact congrArg El.val (h rfl)
  let w : Point (puncture p) := ⟨z.val, z.property, ne⟩
  refine ⟨(slope f p w).val, ⟨(slope f p w).mem, _, rfl,
    fun h => (ne (congrArg Subtype.val h)).elim, slope_spec f p w⟩, ?_⟩
  rintro _ ⟨_, t, rfl, _, ht⟩
  exact congrArg El.val ((slope_eq f p w).mpr ht).symm

def extension (f : RFun D) (p : Point D) (L : El F) : RFun D :=
  fun z => out F _ (factor_rule em f p L z)

theorem extension_eq (f : RFun D) (p : Point D) (L : El F) (z : Point D) :
    (z = p → extension em f p L z = L) ∧
    (z.val-p.val)*extension em f p L z = f z - f p := by
  obtain ⟨t, e, k⟩ := (output_spec (factor_rule em f p L z)).2
  exact (show t = extension em f p L z from El.ext e) ▸ k

theorem Deriv.factor (h : Deriv f p L) : Factor f p L (extension em f p L) := by
  have e := (extension_eq em f p L p).1 rfl
  refine ⟨?_, e, fun z => (extension_eq em f p L z).2⟩
  intro ε
  obtain ⟨r, t⟩ := (deriv_iff.mp h).2 ε
  refine ⟨r, fun z hz => ?_⟩
  rcases em (z.val = p.val) with he | ne
  · rw [show z = p from Subtype.ext he]
    exact center _ _
  let w : Point (puncture p) := ⟨z.val, z.property, ne⟩
  rw [e, ← show slope f p w = extension em f p L z from
    (slope_eq f p w).mpr (extension_eq em f p L z).2]
  exact t w hz

theorem Deriv.cont (h : Deriv f p L) : ContAt f p := by
  obtain ⟨k, _, t⟩ := h.factor em
  have c := (((continuous_inclusion D p).sub (continuous_const D p.val p)).mul k).add
    (continuous_const D (f p) p)
  have e : addFun (mulFun (subFun (inclusion D) (constFun D p.val))
      (extension em f p L)) (constFun D (f p)) = f := by
    funext z
    exact (congrArg (fun u => u + f p) (t z)).trans (minus_plus _ _)
  rwa [e] at c

theorem Deriv.add (h : Deriv f p L) (k : Deriv g p M) : Deriv (addFun f g) p (L+M) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.factor em
  obtain ⟨k₁, k₂, k₃⟩ := k.factor em
  refine Factor.deriv ⟨h₁.add k₁, congrArg₂ (· + ·) h₂ k₂, fun z => ?_⟩ h.acc
  unfold addFun
  rw [times_plus, h₃, k₃, minus_sum]

theorem Deriv.scale (h : Deriv f p L) (c : El F) : Deriv (scaleFun c f) p (c*L) := by
  obtain ⟨u, v, w⟩ := h.factor em
  refine Factor.deriv ⟨u.scale c, congrArg (c * ·) v, fun z => ?_⟩ h.acc
  unfold scaleFun
  rw [← times_assoc, times_comm _ c, times_assoc, w, times_minus]

theorem Deriv.neg (h : Deriv f p L) : Deriv (D := D) (fun z => -f z) p (-L) := by
  have k := h.scale em (-1)
  rwa [neg_scale, neg_times, one_times] at k

theorem Deriv.sub (h : Deriv f p L) (k : Deriv g p M) : Deriv (subFun f g) p (L-M) :=
  h.add em (k.neg em)

theorem Deriv.mul (h : Deriv f p L) (k : Deriv g p M) :
    Deriv (mulFun f g) p (L*g p + f p*M) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.factor em
  obtain ⟨k₁, k₂, k₃⟩ := k.factor em
  refine Factor.deriv ⟨(h₁.mul (k.cont em)).add ((continuous_const D (f p) p).mul k₁),
    ?_, fun z => ?_⟩ h.acc
  · unfold addFun mulFun constFun
    rw [h₂, k₂]
  · unfold addFun mulFun constFun
    rw [times_plus, ← times_assoc, h₃, times_comm (f z - f p), times_minus,
      times_comm (g z) (f z), times_comm (g z) (f p),
      ← times_assoc, times_comm _ (f p), times_assoc, k₃, times_minus, sub_chain]

theorem deriv_affine (p : Point D) (ha : p.val ∈ derived D) (m c : El F) :
    Deriv (D := D) (fun z => m*z.val+c) p m := by
  have h := ((deriv_inclusion p ha).scale em m).add em (deriv_const p ha c)
  rwa [times_one, plus_zero] at h

theorem Deriv.square (h : Deriv f p L) :
    Deriv (mulFun f f) p (f p*L + f p*L) := by
  have k := h.mul em h
  rwa [times_comm L] at k

theorem deriv_square (p : Point D) (ha : p.val ∈ derived D) :
    Deriv (D := D) (fun z => z.val*z.val) p (p.val+p.val) := by
  have h := (deriv_inclusion p ha).square em
  rwa [times_one] at h

end

end TratadoAnalisis.Chapter19
