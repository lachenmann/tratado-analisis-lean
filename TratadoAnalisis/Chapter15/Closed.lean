import TratadoAnalisis.Chapter15.Interior

/-! §15.3. Exterior y cerrados. Fallo de las leyes infinitas por bolas concéntricas. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

universe v

theorem empty_by (h : ∀ x ∈ A, False) : A = ∅ :=
  Set.ext fun x => ⟨h x, fun k => False.elim k⟩

theorem disjoint_iff : A ∩ B = ∅ ↔ ∀ x ∈ A, x ∉ B := by
  refine ⟨fun h x a b => ?_, fun h => empty_by fun x t => h x t.1 t.2⟩
  have t : x ∈ A ∩ B := ⟨a, b⟩
  rw [h] at t
  exact t

def exterior (A : Set (El F)) := interior Aᶜ

theorem exterior_iff : x ∈ exterior A ↔ ∃ r : Rad F, ball x r ∩ A = ∅ := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨r, disjoint_iff.mpr fun _ a => h a⟩
  · rintro ⟨r, h⟩
    exact ⟨r, fun y => disjoint_iff.mp h y⟩

theorem exterior_interior (A : Set (El F)) : exterior A = interior Aᶜ := rfl
theorem open_exterior (A : Set (El F)) : OpenSet (exterior A) := open_interior _
theorem exterior_sub : exterior A ⊆ Aᶜ := interior_sub
theorem exterior_disjoint (A : Set (El F)) : exterior A ∩ A = ∅ :=
  disjoint_iff.mpr fun _ a => exterior_sub a
theorem exterior_separated (A : Set (El F)) : exterior A ∩ interior A = ∅ :=
  disjoint_iff.mpr fun _ a b => exterior_sub a (interior_sub b)
theorem exterior_anti (h : A ⊆ B) : exterior B ⊆ exterior A :=
  interior_mono (fun _ k t => k (h t))

def ClosedSet (A : Set (El F)) := OpenSet Aᶜ
theorem closed_iff_exterior : ClosedSet A ↔ exterior A = Aᶜ := open_iff

theorem closed_iff_disjoint :
    ClosedSet A ↔ ∀ x ∉ A, ∃ r : Rad F, ball x r ∩ A = ∅ :=
  ⟨fun h x a => exterior_iff.mp (h x a), fun h x a => exterior_iff.mpr (h x a)⟩

theorem closed_empty (F : OrderedFieldData.{u}) : ClosedSet (∅ : Set (El F)) :=
  fun _ _ => ⟨unitRad F, fun _ _ k => k⟩

theorem closed_all (F : OrderedFieldData.{u}) : ClosedSet (Set.univ : Set (El F)) :=
  fun _ a => False.elim (a trivial)

theorem closed_union (h : ClosedSet A) (k : ClosedSet B) : ClosedSet (A ∪ B) := by
  intro x t
  have a := neighbor_inter (h x (fun p => t (Or.inl p))) (k x (fun p => t (Or.inr p)))
  exact neighbor_mono (fun _ b c => Or.elim c b.1 b.2) a

def finiteUnion : List (Set (El F)) → Set (El F)
  | [] => ∅
  | a :: l => a ∪ finiteUnion l

theorem closed_finiteUnion (l : List (Set (El F))) (h : ∀ i ∈ l, ClosedSet i) :
    ClosedSet (finiteUnion l) := by
  induction l with
  | nil => exact closed_empty F
  | cons a l ih =>
    exact closed_union (h a List.mem_cons_self) (ih fun i k => h i (List.mem_cons_of_mem _ k))

variable (em : ∀ p : Prop, p ∨ ¬p)

include em

theorem recover_prop {p : Prop} (h : ¬¬p) : p := (em p).resolve_right h

theorem twice_compl (A : Set (El F)) : Aᶜᶜ = A :=
  Set.ext fun _ => ⟨fun h => recover_prop em h, fun h k => k h⟩

theorem closed_compl : ClosedSet Aᶜ ↔ OpenSet A := by
  unfold ClosedSet
  rw [twice_compl em]

theorem closed_interOf {ι : Type v} {f : ι → Set (El F)} (h : ∀ i, ClosedSet (f i)) :
    ClosedSet (interOf f) := by
  intro x a
  apply recover_prop em
  intro b
  apply a
  intro i
  exact recover_prop em fun p =>
    b (neighbor_mono (A := (f i)ᶜ) (fun _ k t => k (t i)) (h i x p))

theorem closed_inter (h : ClosedSet A) (k : ClosedSet B) : ClosedSet (A ∩ B) := by
  intro x a
  rcases em (x ∈ A) with p | p
  · exact neighbor_mono (A := Bᶜ) (fun _ b c => b c.2) (k x (fun q => a ⟨p, q⟩))
  · exact neighbor_mono (A := Aᶜ) (fun _ b c => b c.1) (h x p)

theorem closed_segment (x y : El F) : ClosedSet (closedSegment x y) := by
  intro z h
  rcases split_lt em z x with l | l
  · exact neighbor_mono (fun _ k p => not_lt_of_ge p.1 k) (open_below x z l)
  · have r := (split_lt em y z).resolve_right fun t => h ⟨l, t⟩
    exact neighbor_mono (fun _ k p => not_lt_of_ge p.2 k) (open_above y z r)

theorem closed_single (x : El F) : ClosedSet ({x} : Set (El F)) := by
  have e : closedSegment x x = {x} := by
    apply Set.ext
    intro y
    exact ⟨fun t => le_antisymm t.2 t.1, fun t => by
      change y = x at t
      subst y
      exact ⟨le_rfl, le_rfl⟩⟩
  rw [← e]
  exact closed_segment em _ _

theorem all_balls (x : El F) : interOf (ball x) = {x} := by
  apply Set.ext
  intro y
  change (∀ r, y ∈ ball x r) ↔ y = x
  refine ⟨fun k => recover_prop em fun h => ?_, ?_⟩
  · exact (lt_irrefl (mag (y - x))) (k ⟨_, dist_pos h⟩)
  · rintro rfl r
    exact center _ _

omit em in
theorem union_outside (x : El F) :
    unionOf (fun r => (ball x r)ᶜ) = ({x} : Set (El F))ᶜ := by
  apply Set.ext
  intro y
  change (∃ r, y ∉ ball x r) ↔ y ≠ x
  constructor
  · rintro ⟨r, h⟩ rfl
    exact h (center _ _)
  · exact fun h => ⟨⟨_, dist_pos h⟩, lt_irrefl (mag (y - x))⟩

theorem finiteness_needed (x : El F) :
    (∀ r, OpenSet (ball x r)) ∧ ¬ OpenSet (interOf (ball x)) ∧
    (∀ r, ClosedSet (ball x r)ᶜ) ∧ ¬ ClosedSet (unionOf (fun r => (ball x r)ᶜ)) := by
  rw [all_balls em, union_outside, closed_compl em]
  exact ⟨open_ball x, not_open_single x, fun r => (closed_compl em).mpr (open_ball x r),
    not_open_single x⟩

end

end TratadoAnalisis.Chapter15
