import TratadoAnalisis.Chapter19.Algebra

/-! §§19.5–6. Dominio de denominador no nulo y composición sin dividir por el incremento interior. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable {p : Point D} {f g : RFun D}

theorem local_acc (ha : a ∈ derived D) (h : Near D a (fun z => z.val ∈ E)) :
    a ∈ derived E := by
  apply acc_iff.mpr
  intro r
  obtain ⟨δ, k⟩ := h
  obtain ⟨s, hs⟩ := neighbor_inter (ball_neighbor a δ) (ball_neighbor a r)
  obtain ⟨x, hx, ne, u⟩ := acc_iff.mp ha s
  exact ⟨x, k ⟨x,hx⟩ ne (hs u).1, ne, (hs u).2⟩

theorem quotient_increment {a b c d u v : El F} (hx : u*b = a) (hy : v*d = c) :
    (u-v)*b = (a-c)-v*(b-d) := by
  rw [times_comm, times_minus, times_comm b u, hx, times_comm b v, times_minus, hy]
  apply plus_cancel (z := v*b-c)
  rw [minus_plus, sub_chain]

theorem quotient_coefficient {u : El F} (hu : u*b = a) (hb : b ≠ 0) (L M : El F) :
    (L-u*M)*recip b hb = ((L*b-a*M)*recip b hb)*recip b hb := by
  apply times_cancel hb
  rw [div_cancel, div_cancel]
  apply times_cancel hb
  rw [div_cancel, times_comm, times_minus, times_comm b L, ← times_assoc, times_comm b u, hu]

variable (em : ∀ P : Prop, P ∨ ¬P)
include em

theorem Deriv.quotient (h : Deriv f p L) (k : Deriv g p M) (nz : g p ≠ 0) :
    Deriv (quotientFun f g) ⟨p.val,p.property,nz⟩
      (((L*g p-f p*M)*recip (g p) nz)*recip (g p) nz) := by
  let q : Point (nonzeroDomain g) := ⟨p.val,p.property,nz⟩
  let u := restrictFun (extension em f p L) (nonzero_sub g)
  let v := restrictFun (extension em g p M) (nonzero_sub g)
  let c := quotientFun f g q
  have hb : c * g p = f p := quotient_value f g q
  rw [← quotient_coefficient hb nz]
  have hu : ContAt u q := (h.factor em).1.restrict _ q.property
  have hv : ContAt v q := (k.factor em).1.restrict _ q.property
  have hr : ContAt (reciprocalFun g) q := (k.cont em).reciprocal nz
  refine Factor.deriv ⟨(hu.sub (hv.scale c)).mul hr, ?_, fun z => ?_⟩
    (((k.cont em).limit k.acc).acc_nonzero nz)
  · change (extension em f p L p - c * extension em g p M p) * recip (g p) nz = _
    rw [(h.factor em).2.1, (k.factor em).2.1]
  · let w : Point D := ⟨z.val,nonzero_sub g z.property⟩
    have ou : (z.val-p.val)*u z = f w-f p := (h.factor em).2.2 w
    have ov : (z.val-p.val)*v z = g w-g p := (k.factor em).2.2 w
    have hz : quotientFun f g z * g w = f w := quotient_value f g z
    have nz' : g w ≠ 0 := nonzero_value g z
    change (z.val-p.val)*((u z-c*v z)*recip (g w) nz') = quotientFun f g z-c
    apply times_cancel nz'
    rw [← times_assoc, div_cancel, quotient_increment hz hb, times_minus,
      ou, ← times_assoc, times_comm _ c, times_assoc, ov]

theorem Deriv.reciprocal (h : Deriv g p M) (nz : g p ≠ 0) :
    Deriv (reciprocalFun g) ⟨p.val,p.property,nz⟩
      ((-M * recip (g p) nz)*recip (g p) nz) := by
  have t := (deriv_const p h.acc 1).quotient em h nz
  have e : quotientFun (constFun D 1) g = reciprocalFun g := funext fun z => one_times _
  rw [e, zero_times, show constFun D 1 p = (1 : El F) from rfl, one_times] at t
  exact (show (0 : El F)-M = -M from zero_plus _) ▸ t

theorem Deriv.compose_all {v : RFun E} (h : Deriv f p L) (sub : ∀ z, f z ∈ E)
    (k : Deriv v ⟨_,sub p⟩ M) :
    Deriv (D := D) (fun z => v ⟨_, sub z⟩) p (M*L) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.factor em
  obtain ⟨k₁,k₂,k₃⟩ := k.factor em
  refine Factor.deriv ⟨((h.cont em).compose_all sub k₁).mul h₁,
    congrArg₂ (· * ·) k₂ h₂, fun z => ?_⟩ h.acc
  change (z.val-p.val)*(extension em v ⟨_,sub p⟩ M ⟨_,sub z⟩ * extension em f p L z) = _
  rw [times_comm (extension em v _ _ _), ← times_assoc, h₃]
  exact k₃ ⟨_,sub z⟩

theorem Deriv.compose {v : RFun E} (h : Deriv f p L) (hp : f p ∈ E)
    (k : Deriv v ⟨_,hp⟩ M) (ha : p.val ∈ derived (effective f E)) :
    Deriv (composeFun v f) ⟨p.val,p.property,hp⟩ (M*L) :=
  (h.restrict (effective_sub f E) ⟨p.property,hp⟩ ha).compose_all em (inner_mem f E) k

end

end TratadoAnalisis.Chapter19
