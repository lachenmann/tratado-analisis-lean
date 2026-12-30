import TratadoAnalisis.Chapter17.Continuity

/-! §§23.1–2. Convergencia de sucesiones con un dominio común. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

abbrev FunSeq (D : Set (El F)) := Nat → RFun D

def atPoint (s : FunSeq D) (p : Point D) : RealSeq F := fun n => s n p

def restrictSeq (s : FunSeq D) (sub : A ⊆ D) : FunSeq A := fun n => restrictFun (s n) sub

def Pointwise (s : FunSeq D) (f : RFun D) := ∀ p, atPoint s p ⟶ᵣ f p

def UniformLimit (s : FunSeq D) (f : RFun D) :=
  ∀ ε : El F, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ∀ x, mag (s n x - f x) < ε

def UniformCauchy (s : FunSeq D) :=
  ∀ ε : El F, 0 < ε → ∃ N : Nat, ∀ n m, N ≤ n → N ≤ m → ∀ x, mag (s n x - s m x) < ε

variable {s : FunSeq D} {f g : RFun D}

theorem UniformLimit.pointwise (h : UniformLimit s f) : Pointwise s f := by
  intro x ε e
  obtain ⟨N, k⟩ := h ε e
  exact ⟨N, fun n hn => k n hn x⟩

theorem uniform_empty (s : FunSeq (∅ : Set (El F))) (f : RFun (∅ : Set (El F))) :
    UniformLimit s f := fun _ _ => ⟨0, fun _ _ x => False.elim x.property⟩

theorem UniformLimit.restrict (h : UniformLimit s f) (sub : A ⊆ D) :
    UniformLimit (restrictSeq s sub) (restrictFun f sub) := by
  intro ε e
  obtain ⟨N, k⟩ := h ε e
  exact ⟨N, fun n hn x => k n hn ⟨_, sub x.property⟩⟩

theorem UniformLimit.cauchy (h : UniformLimit s f) : UniformCauchy s := by
  intro ε e
  obtain ⟨N, k⟩ := h _ (half_pos e)
  refine ⟨N, fun n m hn hm x => ?_⟩
  rw [← sub_chain (s n x) (f x) (s m x)]
  exact error_add (k n hn x) (by rw [dist_symm]; exact k m hm x)

theorem UniformCauchy.restrict (h : UniformCauchy s) (sub : A ⊆ D) :
    UniformCauchy (restrictSeq s sub) := by
  intro ε e
  obtain ⟨N, k⟩ := h ε e
  exact ⟨N, fun n m hn hm x => k n m hn hm ⟨_, sub x.property⟩⟩

theorem UniformCauchy.atPoint (h : UniformCauchy s) (x : Point D) :
    IsCauchy (atPoint s x) := by
  intro ε e
  obtain ⟨N, k⟩ := h ε e
  exact ⟨N, fun n m hn hm => k n m hn hm x⟩

theorem UniformCauchy.of_pointwise (h : UniformCauchy s) (p : Pointwise s f) :
    UniformLimit s f := by
  intro ε e
  obtain ⟨N, k⟩ := h _ (half_pos e)
  refine ⟨N, fun n hn x => ?_⟩
  obtain ⟨M, l⟩ := p x _ (half_pos e)
  rw [← sub_chain (s n x) (s (max N M) x) (f x)]
  exact error_add (k _ _ hn (Nat.le_max_left _ _) x) (l _ (Nat.le_max_right _ _))

theorem cauchy_union (ha : A ⊆ D) (hb : B ⊆ D) (cover : D ⊆ A ∪ B) :
    UniformCauchy s ↔ UniformCauchy (restrictSeq s ha) ∧ UniformCauchy (restrictSeq s hb) := by
  refine ⟨fun h => ⟨h.restrict ha, h.restrict hb⟩, ?_⟩
  rintro ⟨u, v⟩ ε e
  obtain ⟨N, k⟩ := u ε e
  obtain ⟨M, l⟩ := v ε e
  refine ⟨max N M, fun n m hn hm x => ?_⟩
  rcases cover x.property with hx | hx
  · exact k n m (le_trans (Nat.le_max_left _ _) hn)
      (le_trans (Nat.le_max_left _ _) hm) ⟨_, hx⟩
  · exact l n m (le_trans (Nat.le_max_right _ _) hn)
      (le_trans (Nat.le_max_right _ _) hm) ⟨_, hx⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em in
theorem Pointwise.unique (h : Pointwise s f) (k : Pointwise s g) : f = g :=
  funext fun x => limit_unique em (h x) (k x)

include em in
theorem UniformLimit.unique (h : UniformLimit s f) (k : UniformLimit s g) : f = g :=
  h.pointwise.unique em k.pointwise

include em in
theorem pointwise_iff : (∃ f, Pointwise s f) ↔ ∀ x, Converges (atPoint s x) := by
  refine ⟨fun ⟨f, h⟩ x => ⟨f x, h x⟩, fun h => ?_⟩
  exact ⟨fun x => limit em (h x), fun x => tends_limit em (h x)⟩

include em C in
theorem UniformCauchy.pointwise_limit (h : UniformCauchy s) : ∃! f, Pointwise s f := by
  obtain ⟨f, hf⟩ := (pointwise_iff em).mpr fun x => (cauchy_iff em C).mpr (h.atPoint x)
  exact ⟨f, hf, fun _ k => k.unique em hf⟩

include em C in
theorem uniform_cauchy : (∃ f, UniformLimit s f) ↔ UniformCauchy s := by
  refine ⟨fun ⟨_, k⟩ => k.cauchy, fun h => ?_⟩
  obtain ⟨f, k, _⟩ := h.pointwise_limit em C
  exact ⟨f, h.of_pointwise k⟩

end

end TratadoAnalisis.Chapter23
