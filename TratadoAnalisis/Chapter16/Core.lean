import TratadoAnalisis.Chapter15.RealTopology

/-! §16.1. Funciones de dominio exacto, aproximación perforada y unicidad del límite. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

/-- Un argumento contiene la prueba de pertenencia a su dominio. -/
abbrev Point (D : Set (El F)) := {x // x ∈ D}
abbrev RFun (D : Set (El F)) := Point D → El F

def restrictFun (f : RFun D) (h : A ⊆ D) : RFun A := fun x => f ⟨x.val, h x.property⟩

def Near (D : Set (El F)) (a : El F) (P : Point D → Prop) :=
  ∃ δ : Rad F, ∀ x : Point D, x.val ≠ a → x.val ∈ ball a δ → P x

/-- Se incluye la acumulación para descartar los límites vacíos. -/
def HasLimit (f : RFun D) (a L : El F) :=
  a ∈ derived D ∧ ∀ ε : Rad F, Near D a (fun x => f x ∈ ball L ε)

variable {P Q : Point D → Prop} {f g : RFun D}

theorem Near.mono (h : Near D a P) (k : ∀ x, P x → Q x) : Near D a Q := by
  obtain ⟨r, t⟩ := h
  exact ⟨r, fun x l b => k x (t x l b)⟩

theorem Near.and (h : Near D a P) (k : Near D a Q) :
    Near D a (fun x => P x ∧ Q x) := by
  obtain ⟨r, u⟩ := h
  obtain ⟨s, v⟩ := k
  obtain ⟨t, ht⟩ := neighbor_inter (ball_neighbor a r) (ball_neighbor a s)
  exact ⟨t, fun x l b => ⟨u x l (ht b).1, v x l (ht b).2⟩⟩

theorem Near.witness (h : Near D a P) (ha : a ∈ derived D) : ∃ x, P x := by
  obtain ⟨r, k⟩ := h
  obtain ⟨x, hx, t, b⟩ := acc_iff.mp ha r
  exact ⟨⟨x, hx⟩, k ⟨x, hx⟩ t b⟩

theorem HasLimit.restrict (h : HasLimit f a L) (k : A ⊆ D) (ha : a ∈ derived A) :
    HasLimit (restrictFun f k) a L := by
  refine ⟨ha, fun ε => ?_⟩
  obtain ⟨r, hr⟩ := h.2 ε
  exact ⟨r, fun x t b => hr ⟨_, k x.property⟩ t b⟩

theorem limit_const (D : Set (El F)) (ha : a ∈ derived D) (c : El F) :
    HasLimit (D := D) (fun _ => c) a c :=
  ⟨ha, fun ε => ⟨unitRad F, fun _ _ _ => center c ε⟩⟩

theorem limit_id (D : Set (El F)) (ha : a ∈ derived D) :
    HasLimit (D := D) (fun x => x.val) a a :=
  ⟨ha, fun ε => ⟨ε, fun _ _ h => h⟩⟩

theorem HasLimit.unique (em : ∀ p : Prop, p ∨ ¬p)
    (h : HasLimit f a L) (k : HasLimit f a M) : L = M := by
  apply recover_prop em
  intro ne
  let ε : Rad F := ⟨_, half_pos (dist_pos ne)⟩
  obtain ⟨x, u, v⟩ := ((h.2 ε).and (k.2 ε)).witness h.1
  have t : mag (L - f x) < half (mag (L-M)) := by
    rw [dist_symm]
    exact u
  have s := error_add t (show mag (f x - M) < half (mag (L-M)) from v)
  rw [sub_chain] at s
  exact lt_irrefl _ s

theorem HasLimit.congr (h : HasLimit f a L) (k : Near D a (fun x => f x = g x)) :
    HasLimit g a L := by
  refine ⟨h.1, fun ε => ((h.2 ε).and k).mono ?_⟩
  intro x t
  rw [← t.2]
  exact t.1

theorem local_iff (k : Near D a (fun x => f x = g x)) :
    HasLimit f a L ↔ HasLimit g a L :=
  ⟨fun h => h.congr k, fun h => h.congr (k.mono fun _ e => e.symm)⟩

theorem change_point (k : ∀ x : Point D, x.val ≠ a → f x = g x) :
    HasLimit f a L ↔ HasLimit g a L :=
  local_iff ⟨unitRad F, fun x t _ => k x t⟩

end

end TratadoAnalisis.Chapter16
