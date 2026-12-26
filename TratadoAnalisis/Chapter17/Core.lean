import TratadoAnalisis.Chapter16.FunctionLimits

/-! §§17.1, 17.4 y 17.6. Continuidad relativa, uniformidad y restricciones. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

/-- La pertenencia al dominio forma parte del tipo del centro. -/
def ContAt (f : RFun D) (a : Point D) :=
  ∀ ε : Rad F, ∃ δ : Rad F, ∀ x : Point D, x.val ∈ ball a.val δ → f x ∈ ball (f a) ε

def Cont (f : RFun D) := ∀ a, ContAt f a

/-- La elección del radio precede a la de los dos argumentos. -/
def Uniform (f : RFun D) :=
  ∀ ε : Rad F, ∃ δ : Rad F, ∀ x y : Point D, x.val ∈ ball y.val δ → f x ∈ ball (f y) ε

def BoundedFun (f : RFun D) := ∃ K : El F, 0 ≤ K ∧ ∀ x, mag (f x) ≤ K

def Separated (g : RFun D) := ∃ m : El F, 0 < m ∧
  ∀ x : Point (nonzeroDomain g), m ≤ mag (restrictFun g (nonzero_sub g) x)

variable {f : RFun D} {p : Point D}

theorem ContAt.restrict (h : ContAt f p) (k : A ⊆ D) (hp : p.val ∈ A) :
    ContAt (restrictFun f k) ⟨p.val, hp⟩ := by
  intro ε
  obtain ⟨δ, t⟩ := h ε
  exact ⟨δ, fun x => t ⟨_, k x.property⟩⟩

theorem Cont.restrict (h : Cont f) (k : A ⊆ D) : Cont (restrictFun f k) :=
  fun x => (h ⟨_, k x.property⟩).restrict k x.property

theorem Uniform.restrict (h : Uniform f) (k : A ⊆ D) : Uniform (restrictFun f k) := by
  intro ε
  obtain ⟨δ, t⟩ := h ε
  exact ⟨δ, fun x y => t ⟨_, k x.property⟩ ⟨_, k y.property⟩⟩

theorem BoundedFun.restrict (h : BoundedFun f) (k : A ⊆ D) :
    BoundedFun (restrictFun f k) := by
  obtain ⟨K, p, t⟩ := h
  exact ⟨K, p, fun x => t ⟨_, k x.property⟩⟩

theorem Uniform.cont (h : Uniform f) : Cont f := by
  intro a ε
  obtain ⟨δ, t⟩ := h ε
  exact ⟨δ, fun x => t x a⟩

theorem ContAt.limit (h : ContAt f p) (ha : p.val ∈ derived D) :
    HasLimit f p.val (f p) := by
  refine ⟨ha, fun ε => ?_⟩
  obtain ⟨δ, t⟩ := h ε
  exact ⟨δ, fun x _ => t x⟩

end

end TratadoAnalisis.Chapter17
