import TratadoAnalisis.Chapter13.Eventually
import TratadoAnalisis.Chapter13.Estimates

/-! §§13.3 y 13.6. Convergencia en un cuerpo ordenado, unicidad y orden. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open AbstractCompleteness.Manual0008 AbstractCompleteness.AbsoluteValue
open AbstractCompleteness.Chapter04Intervals

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

def Tends (a : RealSeq F) (x : El F) : Prop :=
  ∀ ε : El F, 0 < ε → Eventual (fun n => mag (a n - x) < ε)

scoped infix:50 " ⟶ᵣ " => Tends

def Converges (a : RealSeq F) : Prop := ∃ x, a ⟶ᵣ x

theorem tends_sets : a ⟶ᵣ x ↔
    ∀ ε : El F, 0 < ε → EventualSet (indices.{u} (fun n => mag (a n - x) < ε)) :=
  ⟨fun h ε e => (eventual_indices _).mpr (h ε e),
    fun h ε e => (eventual_indices.{u} _).mp (h ε e)⟩

theorem tends_between : a ⟶ᵣ x ↔ ∀ ε : El F, 0 < ε →
    Eventual (fun n => x - ε < a n ∧ a n < x + ε) :=
  ⟨fun h ε e => (h ε e).mono fun _ => (error_lt _ _ _).mp,
    fun h ε e => (h ε e).mono fun _ => (error_lt _ _ _).mpr⟩

theorem tends_intervals : a ⟶ᵣ x ↔ ∀ ε : El F, 0 < ε →
    Eventual (fun n => (a n).val ∈ openInterval F.S F.ord (x - ε).val (x + ε).val) := by
  rw [tends_between]
  exact ⟨fun h ε e => (h ε e).mono fun n k => ZFSet.mem_sep.mpr ⟨(a n).mem, k⟩,
    fun h ε e => (h ε e).mono fun _ k => (ZFSet.mem_sep.mp k).2⟩

theorem tends_constant (x : El F) : constant x ⟶ᵣ x := by
  intro ε e
  apply Eventual.all
  intro n
  change mag (x - x) < ε
  rwa [sub_same, mag_of_nonneg le_rfl]

theorem Tends.above (h : a ⟶ᵣ x) (l : y < x) : Eventual (fun n => y < a n) := by
  have e : x - (x - y) = y := by
    apply plus_cancel (z := x - y)
    rw [minus_plus, plus_comm y, minus_plus]
  exact (tends_between.mp h _ ((sub_pos_iff _ _).mpr l)).mono fun _ k => e ▸ k.1

theorem Tends.below (h : a ⟶ᵣ x) (l : x < y) : Eventual (fun n => a n < y) := by
  have e : x + (y - x) = y := (plus_comm _ _).trans (minus_plus y x)
  exact (tends_between.mp h _ ((sub_pos_iff _ _).mpr l)).mono fun _ k => e ▸ k.2

theorem between_el (h : x < y) : ∃ t, x < t ∧ t < y := by
  have p := (sub_pos_iff y x).mpr h
  have k := (translate_lt _ _ x).mpr (half_lt p)
  rw [minus_plus, plus_comm (half _)] at k
  exact ⟨_, lt_plus x (half_pos p), k⟩

theorem Tends.separate (h : a ⟶ᵣ x) (k : b ⟶ᵣ y) (l : x < y) :
    Eventual (fun n => a n < b n) := by
  obtain ⟨_, hl, hr⟩ := between_el l
  exact ((h.below hl).and (k.above hr)).mono fun _ t => lt_trans t.1 t.2

theorem Tends.nonzero (h : a ⟶ᵣ x) (k : x ≠ 0) : Eventual (fun n => a n ≠ 0) := by
  rcases comparable x 0 with t | t
  · exact (h.below (lt_of_le_of_ne t k)).mono fun _ q => ne_of_lt q
  · exact (h.above (lt_of_le_of_ne t (Ne.symm k))).mono fun _ q => ne_of_gt q

theorem squeeze (h : a ⟶ᵣ x) (k : c ⟶ᵣ x) (l : Eventual (fun n => a n ≤ b n))
    (r : Eventual (fun n => b n ≤ c n)) : b ⟶ᵣ x := by
  apply tends_between.mpr
  intro ε e
  exact (((h.above (sub_small x e)).and l).and (r.and (k.below (lt_plus x e)))).mono
    fun _ t => ⟨lt_of_lt_of_le t.1.1 t.1.2, lt_of_le_of_lt t.2.1 t.2.2⟩

theorem squeeze_mag (h : a ⟶ᵣ 0) (k : Eventual (fun n => mag (b n) ≤ a n)) : b ⟶ᵣ 0 := by
  intro ε e
  apply (k.and (h.below e)).mono
  intro n t
  rw [minus_zero]
  exact lt_of_le_of_lt t.1 t.2

theorem Tends.congr (h : a ⟶ᵣ x) (k : Agree a b) : b ⟶ᵣ x := by
  intro ε e
  exact ((h ε e).and k).mono fun _ t => t.2 ▸ t.1

theorem Agree.tends_iff (k : Agree a b) : a ⟶ᵣ x ↔ b ⟶ᵣ x :=
  ⟨fun h => h.congr k, fun h => h.congr k.symm⟩

theorem Agree.converges_iff (k : Agree a b) : Converges a ↔ Converges b :=
  exists_congr fun _ => k.tends_iff

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem le_of_no_lt (h : ¬ y < x) : x ≤ y := by
  rcases em (x ≤ y) with k | k
  · exact k
  exact (h (lt_iff_le_not_ge.mpr ⟨(comparable y x).resolve_right k, k⟩)).elim

theorem limit_order (h : a ⟶ᵣ x) (k : b ⟶ᵣ y) (l : Eventual (fun n => a n ≤ b n)) :
    x ≤ y := by
  apply le_of_no_lt em
  intro e
  obtain ⟨_, v, w⟩ := (l.and (k.separate h e)).witness
  exact not_lt_of_ge v w

theorem limit_unique (h : a ⟶ᵣ x) (k : a ⟶ᵣ y) : x = y :=
  le_antisymm (limit_order em h k (Eventual.all fun _ => le_rfl))
    (limit_order em k h (Eventual.all fun _ => le_rfl))

theorem limit_existsUnique (h : Converges a) : ∃! x, a ⟶ᵣ x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx, fun _ k => limit_unique em k hx⟩

theorem limit_rule (h : Converges a) :
    ∃! v, v ∈ F.S ∧ ∃ x : El F, v = x.val ∧ a ⟶ᵣ x := by
  obtain ⟨x, hx, hu⟩ := limit_existsUnique em h
  refine ⟨_, ⟨x.mem, x, rfl, hx⟩, ?_⟩
  rintro _ ⟨_, y, rfl, hy⟩
  exact congrArg El.val (hu _ hy)

def limit (h : Converges a) : El F := out F _ (limit_rule em h)

theorem tends_limit (h : Converges a) : a ⟶ᵣ limit em h := by
  obtain ⟨x, e, hx⟩ := (output_spec (limit_rule em h)).2
  have eq : limit em h = x := El.ext e
  rwa [eq]

theorem limit_eq_iff (h : Converges a) : limit em h = x ↔ a ⟶ᵣ x :=
  ⟨fun e => e ▸ tends_limit em h, fun k => limit_unique em (tends_limit em h) k⟩

theorem limit_congr (ha : Converges a) (hb : Converges b) (k : Agree a b) :
    limit em ha = limit em hb :=
  limit_unique em ((tends_limit em ha).congr k) (tends_limit em hb)

end

end TratadoAnalisis.Chapter13
