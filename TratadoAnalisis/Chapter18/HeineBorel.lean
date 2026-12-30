import TratadoAnalisis.Chapter18.ClosedInterval

/-! §§18.1.8 y 18.3. Una cubierta por intervalos crecientes da la acotación.
La separación de un punto exterior utiliza una subcubierta de bolas
con radios explícitos. -/

namespace TratadoAnalisis.Chapter18

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17
open Naturals.Foundational Naturals.ArithmeticBridge
open Foundations.IndexedFamily Foundations.FunctionSpace

noncomputable section

variable {F : OrderedFieldData.{u}} {K : Set (El F)}

def expanding (F : OrderedFieldData.{u}) (n : Nat) : Set (El F) :=
  ball 0 ⟨num F (n + 1), numeral_pos F n⟩

theorem expanding_segment (F : OrderedFieldData.{u}) (n : Nat) :
    expanding F n = Chapter15.segment (-(num F (n + 1))) (num F (n + 1)) := by
  rw [expanding, ball_segment]
  change Chapter15.segment (0 + -(num F (n + 1))) (0 + num F (n + 1)) = _
  rw [zero_plus, zero_plus]

theorem expanding_open (F : OrderedFieldData.{u}) (n : Nat) : OpenSet (expanding F n) :=
  open_ball _ _

theorem expanding_mono {m n : Nat} (h : m ≤ n) : expanding F m ⊆ expanding F n :=
  smaller_ball ((num_le F (m+1) (n+1)).mp (Nat.succ_le_succ h))

/-- También la lista vacía admite una cota de índices. -/
theorem finite_index_bound (l : List Nat) : ∃ m, ∀ i ∈ l, i ≤ m := by
  induction l with
  | nil => exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
  | cons n l ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max n m, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (hm i h) (Nat.le_max_right _ _)

theorem expanding_bound {l : List Nat} (h : Subcover K (expanding F) l) :
    ∃ m, K ⊆ expanding F m := by
  obtain ⟨m, hm⟩ := finite_index_bound l
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨i, hi, t⟩ := h x hx
  exact expanding_mono (hm i hi) t

theorem expanding_no_subcover (F : OrderedFieldData.{u}) (l : List Nat) :
    ¬ Subcover Set.univ (expanding F) l := by
  intro h
  obtain ⟨m, hm⟩ := expanding_bound h
  rw [expanding_segment] at hm
  exact lt_irrefl _ (hm (Set.mem_univ (num F (m+1)))).2

theorem expanding_covers (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) :
    Covers Set.univ (expanding F) := by
  intro x _
  obtain ⟨⟨y, n, rfl⟩, hy⟩ := numerals_unbounded em C (mag x)
  refine ⟨n, ?_⟩
  change mag (x - 0) < num F (n+1)
  rw [minus_zero]
  exact lt_of_lt_of_le hy ((num_le F n (n+1)).mp (Nat.le_succ _))

/-- El triple explícito de la cubierta de §18.1.8 tiene reunión igual al portador. -/
theorem expanding_graph (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) :
    let g := omegaFamily (expanding F)
    IsIndexedSetFamily omegaTA F.S g ∧
    (∀ n, FunctionValue omegaTA (ZFSet.powerset F.S) g (natEncode n) (encode (expanding F n))) ∧
    indexedUnion omegaTA F.S g = F.S := by
  intro g
  have h : IsIndexedSetFamily omegaTA F.S g := omega_family _
  refine ⟨h, omega_value _, ZFSet.ext fun v => ⟨fun k => indexedUnion_subset h k, ?_⟩⟩
  intro hv
  obtain ⟨n, hn⟩ := expanding_covers em C ⟨v, hv⟩ trivial
  exact (mem_indexedUnion_iff h).mpr ⟨_, natEncode_mem_omegaTA n, _, omega_value _ n,
    (mem_encode (x := ⟨v, hv⟩)).mpr hn⟩

/-- Cambio de universo del índice natural, conservando los índices elegidos. -/
theorem Compact.natural_subcover (h : Compact K) (U : Nat → Set (El F))
    (ho : ∀ i, OpenSet (U i)) (hc : Covers K U) : ∃ l, Subcover K U l := by
  let V (i : ULift.{u+1} Nat) := U i.down
  have cov : Covers K V := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact ⟨⟨i⟩, hi⟩
  obtain ⟨l, hl⟩ := h V (fun i => ho i.down) cov
  refine ⟨l.map ULift.down, fun x hx => ?_⟩
  obtain ⟨i, hi, t⟩ := hl x hx
  exact ⟨i.down, List.mem_map.mpr ⟨i, hi, rfl⟩, t⟩

/-- §18.1.8. Ninguna selección finita de los intervalos cubre la recta. -/
theorem not_compact_univ (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) :
    ¬ Compact (Set.univ : Set (El F)) := by
  intro h
  obtain ⟨l, hl⟩ := h.natural_subcover _ (expanding_open F) (expanding_covers em C)
  exact expanding_no_subcover F l hl

/-- §18.3.1. La escala de §15.8 no admite una cota inferior positiva. -/
theorem no_common_radius (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) :
    ¬ ∃ r : Rad F, ∀ n, r.val ≤ (eta F n).val := by
  rintro ⟨r, hr⟩
  obtain ⟨n, hn⟩ := cofinal_radii em C r
  exact not_lt_of_ge (hr n) (hn n le_rfl).2

/-- §18.3.2. La misma cubierta ofrece dos cotas aun para el vacío. -/
theorem Compact.bounded (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (h : Compact K) :
    BoundedDomain K := by
  obtain ⟨l, hl⟩ := h.natural_subcover _ (expanding_open F)
    (fun x _ => expanding_covers em C x trivial)
  obtain ⟨m, hm⟩ := expanding_bound hl
  rw [expanding_segment] at hm
  exact ⟨_, _, fun _ hx => segment_sub (hm hx)⟩

/-- §18.3.3. Basta la mitad de la distancia porque las dos bolas son abiertas.
El mínimo sólo se toma cuando la subcubierta tiene algún índice. -/
theorem Compact.closed (h : Compact K) : ClosedSet K := by
  intro x hx
  let r (y : Point K) : Rad F :=
    ⟨half (mag (x - y.val)), half_pos (dist_pos fun e => hx (e.symm ▸ y.property))⟩
  let U (y : Point K) := ball y.val (r y)
  obtain ⟨l, hl⟩ := h U (fun _ => open_ball _ _)
    (fun y hy => ⟨⟨y, hy⟩, center y _⟩)
  cases l with
  | nil =>
    refine ⟨unitRad F, fun z _ hz => ?_⟩
    obtain ⟨i, hi, _⟩ := hl z hz
    exact List.not_mem_nil hi
  | cons y l =>
    obtain ⟨i, _, hm⟩ := finite_min r (List.cons_ne_nil y l)
    refine ⟨r i, fun z hzx hz => ?_⟩
    obtain ⟨j, hj, hzj⟩ := hl z hz
    have t : mag (x - z) < half (mag (x - j.val)) := by
      rw [dist_symm x z]
      exact lt_of_lt_of_le hzx (hm j hj)
    have k := error_add t (show mag (z - j.val) < half (mag (x - j.val)) from hzj)
    rw [sub_chain] at k
    exact lt_irrefl _ k

/-- §18.3.4. Equivalencia por cubiertas, sin hipótesis de elección numerable. -/
theorem heine_borel (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) :
    Compact K ↔ ClosedSet K ∧ BoundedDomain K := by
  refine ⟨fun h => ⟨h.closed, h.bounded em C⟩, ?_⟩
  rintro ⟨hc, a, b, hb⟩
  have e : closedSegment a b ∩ K = K :=
    Set.ext fun _ => ⟨fun t => t.2, fun t => ⟨hb t, t⟩⟩
  have hi : Compact (closedSegment a b ∩ K) :=
    Compact.inter_closed em (compact_closedSegment em C a b) hc
  rwa [e] at hi

/-- El intervalo abierto no degenerado es acotado, pero omite sus extremos. -/
theorem open_segment_example {a b : El F} (hab : a < b) :
    BoundedDomain (Chapter15.segment a b) ∧ ¬ Compact (Chapter15.segment a b) := by
  refine ⟨⟨a, b, segment_sub⟩, fun h => ?_⟩
  obtain ⟨r, hr⟩ := h.closed a (fun k => lt_irrefl _ k.1)
  obtain ⟨x, hx, hxr⟩ := (endpoints hab).1 r
  exact hr hxr hx

/-- Un compacto puede omitir un intervalo entero entre dos de sus puntos. -/
theorem compact_pair (a b : El F) :
    Compact ({a, b} : Set (El F)) ∧ ∀ x ∈ Chapter15.segment a b, x ∉ ({a, b} : Set (El F)) := by
  refine ⟨compact_union (compact_singleton a) (compact_singleton b), fun x hx h => ?_⟩
  exact Or.elim h (ne_of_gt hx.1) (ne_of_lt hx.2)

end

end TratadoAnalisis.Chapter18
