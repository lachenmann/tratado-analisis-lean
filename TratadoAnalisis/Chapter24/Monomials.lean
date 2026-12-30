import TratadoAnalisis.Chapter24.Derivative
import TratadoAnalisis.Chapter23.Differentiation

/-! §24.7.5. Derivación en cerrados interiores y transporte local al dominio abierto. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

theorem derivative_partial (A : RealSeq F) (c : El F) (p : Point D)
    (em : ∀ t : Prop, t ∨ ¬t) (hp : p.val ∈ derived D) (n : Nat) :
    Deriv (partialSums (terms A c D) (n+1)) p (partialSums (terms (formalDeriv A) c D) n p) := by
  have k (m : Nat) : Deriv (terms A c D (m+1)) p (terms (formalDeriv A) c D m p) := by
    have z := (shift_deriv em c m hp).scale em (A (m+1))
    rw [← times_assoc, times_comm (A _)] at z
    exact z
  induction n with
  | zero =>
    have z : terms A c D 0 = constFun _ (A 0) := funext fun _ => times_one _
    rw [partial_step, partial_zero, z]
    have h := (deriv_const p hp (A 0)).add em (k 0)
    rwa [zero_plus] at h
  | succ n ih => exact ih.add em (k (n+1))

theorem next_uniform {s : FunSeq D} {f : RFun D} (h : UniformLimit s f) :
    UniformLimit (fun n => s (n+1)) f := by
  intro ε e
  obtain ⟨N, k⟩ := h ε e
  exact ⟨N, fun n hn => k _ (Nat.le_succ_of_le hn)⟩

theorem restrict_deriv_back {p : Point D} {f : RFun D} {L : El F} (sub : E ⊆ D)
    (hp : p.val ∈ E) (δ : Rad F) (k : ball p.val δ ⊆ E)
    (h : Deriv (restrictFun f sub) ⟨p.val,hp⟩ L) : Deriv f p L := by
  refine deriv_iff.mpr ⟨derived_mono sub h.acc, fun ε => ?_⟩
  obtain ⟨r, t⟩ := (deriv_iff.mp h).2 ε
  obtain ⟨u, hu, hv⟩ := common_radius r δ
  exact ⟨u, fun z hz => t ⟨z.val, k (smaller_ball hv hz), z.property.2⟩ (smaller_ball hu hz)⟩

theorem local_segment {p : Point D} (ho : OpenSet D)
    (h : InteriorRadius A (mag (p.val-c))) :
    ∃ r, 0 ≤ r ∧ InteriorRadius A r ∧ ∃ δ : Rad F,
      closedSegment (p.val - δ.val) (p.val + δ.val) ⊆ D ∧
      ∀ y ∈ closedSegment (p.val - δ.val) (p.val + δ.val), mag (y-c) ≤ r := by
  obtain ⟨t, ht, w⟩ := inside_larger h
  let r : Rad F := ⟨t, lt_of_le_of_lt (mag_pos _) ht⟩
  obtain ⟨u, hu⟩ := neighbor_inter (ho _ p.property) (open_ball c r _ ht)
  have k : closedSegment (p.val - half u.val) (p.val + half u.val) ⊆ ball p.val u := by
    intro y hy
    have e := radial_segment (c := p.val) (r := half u.val) ⟨y, hy⟩
    exact lt_of_le_of_lt e (half_lt u.property)
  exact ⟨t, r.property.le, w, halfRadius u, fun _ a => (hu (k a)).1,
    fun y a => (show mag (y-c) < t from (hu (k a)).2).le⟩

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)

include em C in
theorem closed_power_deriv {f g : RFun (closedSegment a b)}
    (hr : 0 ≤ r) (h : InteriorRadius A r)
    (k : ∀ y ∈ closedSegment a b, mag (y-c) ≤ r)
    (hf : ∀ p, SumsTo (term A c p.val) (f p))
    (hg : ∀ p, SumsTo (term (formalDeriv A) c p.val) (g p))
    (x : Point (closedSegment a b)) (hx : x.val ∈ Chapter15.segment a b) :
    Deriv f x (g x) := by
  let s := terms A c (closedSegment a b)
  let d := terms (formalDeriv A) c (Chapter15.segment a b)
  have v : UniformLimit (partialSums s) f := by
    obtain ⟨z, hz⟩ := (radial_uniform em C hr h
      (fun p : Point (closedSegment a b) => k _ p.property)).2
    exact hz.pointwise.unique em (show Pointwise _ f from hf) ▸ hz
  have u : UniformLimit (partialSums d) (restrictFun g segment_sub) := by
    obtain ⟨z, hz⟩ := (radial_uniform em C hr ((derivative_interior em C).mpr h)
      (fun p : Point (Chapter15.segment a b) => k _ (segment_sub p.property))).2
    exact hz.pointwise.unique em (show Pointwise _ (restrictFun g segment_sub)
      from fun p => hg ⟨_, segment_sub p.property⟩) ▸ hz
  have z := differentiate_limit em C (fun n => partial_cont (centered_cont A c _) (n+1))
    (show DerivativeSeq (fun n => partialSums s (n+1)) (partialSums d) from
      fun n p => derivative_partial A c _ em (segment_acc p.property) n) u (next_uniform v)
  exact z.2 ⟨_, hx⟩

include em C in
theorem power_deriv {f g : RFun D} (ho : OpenSet D)
    (h : ∀ x ∈ D, InteriorRadius A (mag (x-c)))
    (hf : ∀ p, SumsTo (term A c p.val) (f p))
    (hg : ∀ p, SumsTo (term (formalDeriv A) c p.val) (g p)) (p : Point D) :
    Deriv f p (g p) := by
  obtain ⟨r, hr, t, δ, sub, k⟩ := local_segment (p := p) ho (h _ p.property)
  have hx : p.val ∈ Chapter15.segment (p.val-δ.val) (p.val+δ.val) := mem_ball.mp (center p.val δ)
  apply restrict_deriv_back sub (segment_sub hx) δ (fun _ hz => segment_sub (mem_ball.mp hz))
  exact closed_power_deriv em C (f := restrictFun f sub) (g := restrictFun g sub)
    hr t k (fun x => hf ⟨_, sub x.property⟩) (fun x => hg ⟨_, sub x.property⟩) _ hx

end

end TratadoAnalisis.Chapter24
