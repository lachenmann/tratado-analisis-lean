import TratadoAnalisis.Chapter16.Core

/-! §§16.6.1–7. Colas y límites infinitos, incompatibilidad y estabilidad local. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {x y a L M : El F}

/-- Los signos indican direcciones, sin añadir puntos al cuerpo. -/
inductive Direction where
  | pos
  | neg

def Beyond (d : Direction) (R x : El F) : Prop :=
  match d with
  | .pos => R < x
  | .neg => x < R

def Unbounded (D : Set (El F)) (d : Direction) :=
  ∀ R : El F, ∃ x : Point D, Beyond d R x.val

def AtTail (D : Set (El F)) (d : Direction) (P : Point D → Prop) :=
  ∃ R : El F, ∀ x : Point D, Beyond d R x.val → P x

/-- Divergencia de las imágenes en un punto de acumulación. -/
def InfiniteAt (f : RFun D) (a : El F) (d : Direction) :=
  a ∈ derived D ∧ ∀ M : El F, Near D a (fun x => Beyond d M (f x))

/-- Convergencia finita de las imágenes en una cola del dominio. -/
def LimitTail (f : RFun D) (d : Direction) (L : El F) :=
  Unbounded D d ∧ ∀ ε : Rad F, AtTail D d (fun x => f x ∈ ball L ε)

/-- El primer signo indica la cola del dominio y el segundo la de las imágenes. -/
def InfiniteTail (f : RFun D) (d e : Direction) :=
  Unbounded D d ∧ ∀ M : El F, AtTail D d (fun x => Beyond e M (f x))

variable {d e : Direction} {f g : RFun D} {P Q : Point D → Prop}

theorem unbounded_above_iff (em : ∀ p : Prop, p ∨ ¬p) :
    Unbounded D .pos ↔ ¬ ∃ R : El F, ∀ x ∈ D, x ≤ R := by
  constructor
  · rintro k ⟨R, h⟩
    obtain ⟨x, t⟩ := k R
    exact not_lt_of_ge (h x.val x.property) t
  · intro h R
    exact recover_prop em fun k =>
      h ⟨R, fun x hx => le_of_no_lt em fun t => k ⟨⟨x, hx⟩, t⟩⟩

theorem unbounded_below_iff (em : ∀ p : Prop, p ∨ ¬p) :
    Unbounded D .neg ↔ ¬ ∃ R : El F, ∀ x ∈ D, R ≤ x := by
  constructor
  · rintro k ⟨R, h⟩
    obtain ⟨x, t⟩ := k R
    exact not_lt_of_ge (h x.val x.property) t
  · intro h R
    exact recover_prop em fun k =>
      h ⟨R, fun x hx => le_of_no_lt em fun t => k ⟨⟨x, hx⟩, t⟩⟩

theorem AtTail.mono (h : AtTail D d P) (k : ∀ x, P x → Q x) : AtTail D d Q := by
  obtain ⟨R, hr⟩ := h
  exact ⟨R, fun x t => k x (hr x t)⟩

theorem AtTail.and (h : AtTail D d P) (k : AtTail D d Q) :
    AtTail D d (fun x => P x ∧ Q x) := by
  obtain ⟨R, hr⟩ := h
  obtain ⟨S, hs⟩ := k
  cases d with
  | pos =>
    rcases comparable R S with l | l
    · exact ⟨S, fun x t => ⟨hr x (lt_of_le_of_lt l t), hs x t⟩⟩
    · exact ⟨R, fun x t => ⟨hr x t, hs x (lt_of_le_of_lt l t)⟩⟩
  | neg =>
    rcases comparable R S with l | l
    · exact ⟨R, fun x t => ⟨hr x t, hs x (lt_of_lt_of_le t l)⟩⟩
    · exact ⟨S, fun x t => ⟨hr x (lt_of_lt_of_le t l), hs x t⟩⟩

theorem AtTail.witness (h : AtTail D d P) (u : Unbounded D d) : ∃ x, P x := by
  obtain ⟨R, hr⟩ := h
  obtain ⟨x, t⟩ := u R
  exact ⟨x, hr x t⟩

theorem LimitTail.unique (em : ∀ p : Prop, p ∨ ¬p)
    (h : LimitTail f d L) (k : LimitTail f d M) : L = M := by
  apply recover_prop em
  intro ne
  let r : Rad F := ⟨_, half_pos (dist_pos ne)⟩
  obtain ⟨x, p, q⟩ := ((h.2 r).and (k.2 r)).witness h.1
  have l : mag (L - f x) < half (mag (L - M)) := by
    rw [dist_symm]
    exact p
  have t := error_add l (show mag (f x - M) < half (mag (L-M)) from q)
  rw [sub_chain] at t
  exact lt_irrefl _ t

private theorem ball_bound (d : Direction) (L : El F) :
    ∃ M, ∀ y ∈ ball L (unitRad F), ¬ Beyond d M y := by
  cases d with
  | pos => exact ⟨L+1, fun _ h => lt_asymm (mem_ball.mp h).2⟩
  | neg => exact ⟨L-1, fun _ h => lt_asymm (mem_ball.mp h).1⟩

theorem HasLimit.not_infinite (h : HasLimit f a L) (d : Direction) : ¬ InfiniteAt f a d := by
  intro k
  obtain ⟨M, b⟩ := ball_bound d L
  obtain ⟨x, l, r⟩ := ((h.2 (unitRad F)).and (k.2 M)).witness h.1
  exact b _ l r

theorem LimitTail.not_infinite (h : LimitTail f d L) (e : Direction) :
    ¬ InfiniteTail f d e := by
  intro k
  obtain ⟨M, b⟩ := ball_bound e L
  obtain ⟨x, l, r⟩ := ((h.2 (unitRad F)).and (k.2 M)).witness h.1
  exact b _ l r

theorem infinite_at_incompatible (h : InfiniteAt f a .pos) : ¬ InfiniteAt f a .neg := by
  intro k
  obtain ⟨x, l, r⟩ := ((h.2 0).and (k.2 0)).witness h.1
  exact lt_asymm (show 0 < f x from l) r

theorem infinite_tail_incompatible (h : InfiniteTail f d .pos) : ¬ InfiniteTail f d .neg := by
  intro k
  obtain ⟨x, l, r⟩ := ((h.2 0).and (k.2 0)).witness h.1
  exact lt_asymm (show 0 < f x from l) r

theorem infinite_at_congr (h : Near D a (fun x => f x = g x)) :
    InfiniteAt f a d ↔ InfiniteAt g a d := by
  constructor
  · exact fun k => ⟨k.1, fun M => (h.and (k.2 M)).mono fun _ t => t.1 ▸ t.2⟩
  · exact fun k => ⟨k.1, fun M => (h.and (k.2 M)).mono fun _ t => t.1.symm ▸ t.2⟩

theorem limit_tail_congr (h : AtTail D d (fun x => f x = g x)) :
    LimitTail f d L ↔ LimitTail g d L := by
  constructor
  · exact fun k => ⟨k.1, fun ε => (h.and (k.2 ε)).mono fun _ t => t.1 ▸ t.2⟩
  · exact fun k => ⟨k.1, fun ε => (h.and (k.2 ε)).mono fun _ t => t.1.symm ▸ t.2⟩

theorem infinite_tail_congr (h : AtTail D d (fun x => f x = g x)) :
    InfiniteTail f d e ↔ InfiniteTail g d e := by
  constructor
  · exact fun k => ⟨k.1, fun M => (h.and (k.2 M)).mono fun _ t => t.1 ▸ t.2⟩
  · exact fun k => ⟨k.1, fun M => (h.and (k.2 M)).mono fun _ t => t.1.symm ▸ t.2⟩

end

end TratadoAnalisis.Chapter16
