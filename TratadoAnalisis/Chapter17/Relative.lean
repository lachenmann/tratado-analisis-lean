import TratadoAnalisis.Chapter17.Core

/-! §17.3. Topología relativa y preimágenes. Se reúnen todas las bolas
admisibles por separación en el conjunto de partes, sin elegir radios. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16
open Foundations.FunctionImage

noncomputable section

variable {F : OrderedFieldData.{u}} {D A V : Set (El F)} {a : Point D} {f : RFun D}

def RelativeOpen (D A : Set (El F)) := ∃ U : Set (El F), OpenSet U ∧ A = D ∩ U

def RelativeClosed (D A : Set (El F)) := A ⊆ D ∧ RelativeOpen D (D \ A)

theorem RelativeOpen.sub (h : RelativeOpen D A) : A ⊆ D := by
  obtain ⟨_, _, rfl⟩ := h
  exact fun _ k => k.1

def GoodBall (D A V : Set (El F)) :=
  ∃ x ∈ A, ∃ r : Rad F, V = ball x r ∧ D ∩ V ⊆ A

def relativeAmbient (D A : Set (El F)) :=
  unionOf (fun V : {V // GoodBall D A V} => V.val)

theorem relativeAmbient_union (D A : Set (El F)) :
    encode (relativeAmbient D A) = ZFSet.sUnion (family (GoodBall D A)) := family_union _

theorem relativeAmbient_open (D A : Set (El F)) : OpenSet (relativeAmbient D A) := by
  apply open_unionOf
  rintro ⟨V, x, _, r, rfl, _⟩
  exact open_ball x r

theorem relative_balls (h : A ⊆ D) :
    RelativeOpen D A ↔ ∀ a ∈ A, ∃ r : Rad F, D ∩ ball a r ⊆ A := by
  constructor
  · rintro ⟨U, k, rfl⟩ x hx
    obtain ⟨r, t⟩ := k x hx.2
    exact ⟨r, fun _ hz => ⟨hz.1, t hz.2⟩⟩
  · intro k
    refine ⟨_, relativeAmbient_open D A, Set.ext fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨r, t⟩ := k x hx
      exact ⟨h hx, ⟨ball x r, x, hx, r, rfl, t⟩, center x r⟩
    · rintro ⟨hx, V, hv⟩
      obtain ⟨_, _, _, _, t⟩ := V.property
      exact t ⟨hx, hv⟩

theorem relative_closed_iff (em : ∀ p : Prop, p ∨ ¬p) :
    RelativeClosed D A ↔ ∃ B, ClosedSet B ∧ A = D ∩ B := by
  constructor
  · rintro ⟨h, U, k, e⟩
    refine ⟨Uᶜ, (closed_compl em).mpr k, Set.ext fun x => ?_⟩
    constructor
    · intro hx
      refine ⟨h hx, fun t => ?_⟩
      have b : x ∈ D \ A := by rw [e]; exact ⟨h hx, t⟩
      exact b.2 hx
    · rintro ⟨hx, t⟩
      apply recover_prop em
      intro b
      have l : x ∈ D \ A := ⟨hx, b⟩
      rw [e] at l
      exact t l.2
  · rintro ⟨B, k, rfl⟩
    refine ⟨fun _ hx => hx.1, Bᶜ, k, Set.ext fun _ => ?_⟩
    exact ⟨fun x => ⟨x.1, fun y => x.2 ⟨x.1, y⟩⟩, fun x => ⟨x.1, fun y => x.2 y.2⟩⟩

theorem relative_self (D : Set (El F)) : RelativeOpen D D :=
  ⟨Set.univ, open_all F, Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩

theorem relative_empty (D : Set (El F)) : RelativeOpen D ∅ ∧ RelativeClosed D ∅ := by
  have sub : (∅ : Set (El F)) ⊆ D := fun _ h => False.elim h
  have e : D \ (∅ : Set (El F)) = D := Set.ext fun _ =>
    ⟨fun h => h.1, fun h => ⟨h, fun t => t⟩⟩
  exact ⟨(relative_balls sub).mpr (fun _ h => False.elim h), sub, e.symm ▸ relative_self D⟩

theorem contAt_open_iff : ContAt f a ↔ ∀ V, OpenSet V → f a ∈ V →
    ∃ W, RelativeOpen D W ∧ a.val ∈ W ∧ W ⊆ effective f V := by
  constructor
  · intro h V k ha
    obtain ⟨ε, t⟩ := k _ ha
    obtain ⟨δ, p⟩ := h ε
    exact ⟨D ∩ ball a.val δ, ⟨_, open_ball _ _, rfl⟩, ⟨a.property, center _ _⟩,
      fun x hx => ⟨hx.1, t (p ⟨x, hx.1⟩ hx.2)⟩⟩
  · intro h ε
    obtain ⟨W, k, ha, t⟩ := h _ (open_ball (f a) ε) (center _ _)
    obtain ⟨δ, p⟩ := (relative_balls k.sub).mp k _ ha
    refine ⟨δ, fun x hx => ?_⟩
    obtain ⟨_, l⟩ := t (p ⟨x.property, hx⟩)
    exact l

theorem cont_open_iff : Cont f ↔ ∀ V, OpenSet V → RelativeOpen D (effective f V) := by
  constructor
  · intro h V k
    apply (relative_balls (effective_sub f V)).mpr
    rintro x ⟨hx, b⟩
    obtain ⟨W, l, m, t⟩ := contAt_open_iff.mp (h ⟨x, hx⟩) V k b
    obtain ⟨δ, p⟩ := (relative_balls l.sub).mp l x m
    exact ⟨δ, fun _ hz => t (p hz)⟩
  · intro h x
    apply contAt_open_iff.mpr
    exact fun V k hx => ⟨_, h V k, ⟨x.property, hx⟩, fun _ t => t⟩

theorem cont_open_graph : Cont f ↔ ∀ V : Set (El F), OpenSet V →
    RelativeOpen D (decode F (functionPreimage (encode D) F.S (funTriple f) (encode V))) := by
  rw [cont_open_iff]
  exact forall_congr' fun V => by rw [← effective_preimage, decode_encode]

theorem empty_continuity (f : RFun (∅ : Set (El F))) :
    Cont f ∧ ∀ V, effective f V = ∅ := by
  refine ⟨fun x => False.elim x.property, fun V => Set.ext fun _ => ?_⟩
  exact ⟨fun h => effective_sub f V h, fun h => False.elim h⟩

/-- §17.3.4. La inclusión de [0,1] y el abierto (-1,1/2). -/
theorem relative_inclusion_example (F : OrderedFieldData.{u}) :
    let D := closedSegment (0 : El F) 1
    let i : RFun D := fun x => x.val
    let V := Chapter15.segment (-1 : El F) (half 1)
    Cont i ∧ OpenSet V ∧ effective i V = leftHalf 0 (half 1) ∧
      RelativeOpen D (effective i V) ∧ ¬ OpenSet (effective i V) := by
  intro D i V
  have h : Cont i := fun _ ε => ⟨ε, fun _ k => k⟩
  have k : OpenSet V := open_segment _ _
  have e : effective i V = leftHalf 0 (half 1) := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨hx, _, t⟩
      exact ⟨hx.1, t⟩
    · rintro ⟨p, t⟩
      have l := sub_small (0 : El F) (pos_one F)
      change 0 + -1 < (0 : El F) at l
      rw [zero_plus] at l
      exact ⟨⟨p, (lt_trans t (half_lt (pos_one F))).le⟩, lt_of_lt_of_le l p, t⟩
  refine ⟨h, k, e, cont_open_iff.mp h V k, ?_⟩
  rw [e]
  exact not_open_left (half_pos (pos_one F))

theorem preimage_complement (f : RFun D) (V : Set (El F)) :
    D \ effective f V = effective f Vᶜ := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨h, k⟩
    exact ⟨h, fun t => k ⟨h, t⟩⟩
  · rintro ⟨h, k⟩
    exact ⟨h, fun t => t.elim fun _ l => k l⟩

theorem cont_closed_iff (em : ∀ p : Prop, p ∨ ¬p) :
    Cont f ↔ ∀ V, ClosedSet V → RelativeClosed D (effective f V) := by
  rw [cont_open_iff]
  constructor
  · intro h V k
    refine ⟨effective_sub _ _, ?_⟩
    rw [preimage_complement]
    exact h _ k
  · intro h V k
    have l := (h Vᶜ ((closed_compl em).mpr k)).2
    rw [preimage_complement, twice_compl em] at l
    exact l

end

end TratadoAnalisis.Chapter17
