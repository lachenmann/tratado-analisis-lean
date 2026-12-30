import TratadoAnalisis.Chapter24.Iterates
import TratadoAnalisis.Chapter20.Remainder

/-! §24.9.1–4. Polinomios y restos de Taylor. Analiticidad como representación local en el interior radial. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

def InfinitelyDifferentiable (g : RFun D) := ∃ f : FunSeq D, SmoothChain f ∧ f 0 = g

def taylorSeq (f : FunSeq D) (p : Point D) : RealSeq F := fun k => f k p * invFac F k
def truncations (f : FunSeq D) (p : Point D) : FunSeq D := fun n => taylorPiece D f p n
def errors (f : FunSeq D) (p : Point D) : FunSeq D := fun n => subFun (f 0) (truncations f p n)

def Represents (g : RFun D) (p : Point D) (A : RealSeq F) (δ : Rad F) :=
  ball p.val δ ⊆ D ∧ (∀ x ∈ ball p.val δ, InteriorRadius A (mag (x-p.val))) ∧
    ∀ x : Point D, x.val ∈ ball p.val δ → SumsTo (term A p.val x.val) (g x)

def AnalyticAt (g : RFun D) (p : Point D) := ∃ A δ, Represents g p A δ
def Analytic (g : RFun D) := ∀ p, AnalyticAt g p

variable {f : FunSeq D} {p : Point D} {A : RealSeq F} {δ : Rad F}

theorem truncations_eq (f : FunSeq D) (p : Point D) :
    truncations f p = partialSums (terms (taylorSeq f p) p.val D) := rfl

theorem errors_center (f : FunSeq D) (p : Point D) (n : Nat) : errors f p n p = 0 := by
  change f 0 p - taylorPiece D f p n p = 0
  rw [taylor_center, sub_same]

theorem errors_mag (f : FunSeq D) (p x : Point D) (n : Nat) :
    mag (errors f p n x - 0) = mag (truncations f p n x - f 0 x) := by
  rw [minus_zero, dist_symm (truncations f p n x)]
  rfl

theorem errors_iff (f : FunSeq D) (p x : Point D) :
    atPoint (errors f p) x ⟶ᵣ 0 ↔ SumsTo (term (taylorSeq f p) p.val x.val) (f 0 x) := by
  change _ ↔ atPoint (truncations f p) x ⟶ᵣ f 0 x
  constructor
  · intro h ε t
    obtain ⟨N, k⟩ := h ε t
    refine ⟨N, fun n hn => ?_⟩
    change mag (truncations f p n x - f 0 x) < ε
    rw [← errors_mag]
    exact k n hn
  · intro h ε t
    obtain ⟨N, k⟩ := h ε t
    refine ⟨N, fun n hn => ?_⟩
    change mag (errors f p n x - 0) < ε
    rw [errors_mag]
    exact k n hn

theorem uniform_errors_iff (f : FunSeq D) (p : Point D) (sub : E ⊆ D) :
    UniformLimit (restrictSeq (errors f p) sub) (constFun E 0) ↔
      UniformLimit (restrictSeq (truncations f p) sub) (restrictFun (f 0) sub) := by
  constructor
  · intro h ε t
    obtain ⟨N, k⟩ := h ε t
    refine ⟨N, fun n hn x => ?_⟩
    let y : Point D := ⟨_, sub x.property⟩
    change mag (truncations f p n y - f 0 y) < ε
    rw [← errors_mag]
    exact k n hn x
  · intro h ε t
    obtain ⟨N, k⟩ := h ε t
    refine ⟨N, fun n hn x => ?_⟩
    change mag (errors f p n ⟨_, sub x.property⟩ - 0) < ε
    rw [errors_mag]
    exact k n hn x

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em

theorem errors_sum (f : FunSeq D) (p x : Point D) :
    atPoint (errors f p) x ⟶ᵣ 0 ↔ ∃ h : x.val ∈ convergence (taylorSeq f p) p.val,
      powerSum em (taylorSeq f p) p.val ⟨x.val, h⟩ = f 0 x := by
  rw [errors_iff]
  constructor
  · intro s
    exact ⟨⟨_, s⟩, limit_unique em (powerSum_spec em (taylorSeq f p) p.val
      ⟨x.val, _, s⟩) s⟩
  · rintro ⟨h, e⟩
    rw [← e]
    exact powerSum_spec em (taylorSeq f p) p.val ⟨x.val,h⟩

include C

theorem represented_coeffs (hf : SmoothChain f) (h : Represents (f 0) p A δ) :
    taylorSeq f p = A := by
  obtain ⟨g, hg, u⟩ := power_chain em C A p.val (open_ball _ _) h.2.1
  have e : restrictSeq f h.1 0 = g 0 := by
    funext x
    exact limit_unique em (h.2.2 ⟨_, h.1 x.property⟩ x.property) (u 0 x)
  have eq := smooth_unique em (hf.restrict h.1 (open_ball _ _)) hg e
  let c : Point (ball p.val δ) := ⟨_, center _ _⟩
  funext k
  change restrictSeq f h.1 k c * invFac F k = A k
  rw [eq]
  exact recover_coefficients em A c g (fun j => u j c) k

theorem analytic_iff (hf : SmoothChain f) (p : Point D) :
    AnalyticAt (f 0) p ↔ ∃ δ : Rad F, ball p.val δ ⊆ D ∧
      ∀ x : Point D, x.val ∈ ball p.val δ → atPoint (errors f p) x ⟶ᵣ 0 := by
  constructor
  · rintro ⟨A, δ, h⟩
    refine ⟨δ, h.1, fun x hx => ?_⟩
    rw [errors_iff, represented_coeffs em C hf h]
    exact h.2.2 x hx
  · rintro ⟨δ, sub, h⟩
    have hs (x : Point D) (hx : x.val ∈ ball p.val δ) := (errors_iff f p x).mp (h x hx)
    let y := p.val + half δ.val
    have z : y - p.val = half δ.val := cancel_increment rfl
    have hy : y ∈ ball p.val δ := by
      change mag (y-p.val) < δ.val
      rw [z, mag_of_nonneg (half_pos δ.property).le]
      exact half_lt δ.property
    have k : ball p.val (halfRadius δ) ⊆ ball p.val δ :=
      smaller_ball (half_lt δ.property).le
    refine ⟨taylorSeq f p, halfRadius δ, Set.Subset.trans k sub, fun x hx => ?_,
      fun x hx => hs x (k hx)⟩
    refine ⟨y - p.val, ?_, _, hs ⟨y, sub hy⟩ hy⟩
    rw [z, mag_of_nonneg (half_pos δ.property).le]
    exact hx

theorem uniform_taylor (hf : SmoothChain f) (h : Represents (f 0) p A δ)
    (hr : 0 ≤ a) (ha : InteriorRadius A a) (k : E ⊆ ball p.val δ)
    (bound : ∀ x : Point E, mag (x.val - p.val) ≤ a) :
    UniformLimit (restrictSeq (errors f p) (Set.Subset.trans k h.1)) (constFun E 0) := by
  apply (uniform_errors_iff _ _ _).mpr
  rw [truncations_eq, represented_coeffs em C hf h]
  obtain ⟨g, t⟩ := (radial_uniform em C hr ha bound).2
  have e : g = restrictFun (f 0) (Set.Subset.trans k h.1) :=
    funext fun x => limit_unique em (t.pointwise x) (h.2.2 ⟨_, h.1 (k x.property)⟩ (k x.property))
  rw [← e]
  exact t

end

end TratadoAnalisis.Chapter24
