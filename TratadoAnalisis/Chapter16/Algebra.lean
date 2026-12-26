import TratadoAnalisis.Chapter16.Core

/-! §§16.3.1–4 y 16.3.7–8. Álgebra y orden de límites en el mismo dominio. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a L M : El F} {f g h : RFun D}

def addFun (f g : RFun D) : RFun D := fun x => f x + g x
def subFun (f g : RFun D) : RFun D := fun x => f x - g x
def scaleFun (c : El F) (f : RFun D) : RFun D := fun x => c * f x
def mulFun (f g : RFun D) : RFun D := fun x => f x * g x
def absFun (f : RFun D) : RFun D := fun x => mag (f x)

theorem HasLimit.bounded (hf : HasLimit f a L) :
    ∃ K : Rad F, Near D a (fun x => mag (f x) < K.val) := by
  have p := lt_of_le_of_lt (mag_pos L) (lt_plus (mag L) (pos_one F))
  rw [plus_comm] at p
  refine ⟨⟨1 + mag L, p⟩, (hf.2 (unitRad F)).mono ?_⟩
  intro x t
  have k := mag_add (f x - L) L
  rw [minus_plus] at k
  exact lt_of_le_of_lt k ((translate_lt _ _ _).mpr t)

theorem HasLimit.add (hf : HasLimit f a L) (hg : HasLimit g a M) :
    HasLimit (addFun f g) a (L + M) := by
  refine ⟨hf.1, fun ε => ?_⟩
  let r : Rad F := ⟨half ε.val, half_pos ε.property⟩
  apply ((hf.2 r).and (hg.2 r)).mono
  intro x t
  change mag ((f x + g x) - (L + M)) < ε.val
  rw [← minus_sum]
  exact error_add t.1 t.2

theorem HasLimit.neg (hf : HasLimit f a L) :
    HasLimit (D := D) (fun x => -f x) a (-L) := by
  refine ⟨hf.1, fun ε => (hf.2 ε).mono ?_⟩
  intro x t
  have e : -f x - -L = -(f x - L) := by
    change -f x + - -L = _
    rw [neg_neg_el, plus_comm, opp_diff]
    rfl
  change mag (-f x - -L) < ε.val
  rw [e, mag_neg]
  exact t

theorem HasLimit.sub (hf : HasLimit f a L) (hg : HasLimit g a M) :
    HasLimit (subFun f g) a (L - M) := hf.add hg.neg

theorem HasLimit.absolute (hf : HasLimit f a L) : HasLimit (absFun f) a (mag L) :=
  ⟨hf.1, fun ε => (hf.2 ε).mono fun x t => lt_of_le_of_lt (reverse_triangle (f x) L) t⟩

/-- El factor acotado sólo se controla en una vecindad perforada. -/
theorem bounded_product_error (hf : HasLimit f a L) (hg : HasLimit g a M) (ε : Rad F) :
    Near D a (fun x => mag (f x * (g x - M)) < ε.val) := by
  obtain ⟨K, b⟩ := hf.bounded
  let r : Rad F := ⟨ε.val * recip K.val (ne_of_gt K.property),
    mul_pos_el ε.property (recip_pos K.property)⟩
  apply (b.and (hg.2 r)).mono
  intro x t
  have p : mag (g x - M) < ε.val * recip K.val (ne_of_gt K.property) := t.2
  have q := (scale_lt _ _ K.property).mpr p
  rw [div_cancel, times_comm] at q
  rw [mag_mul]
  exact lt_of_le_of_lt (mul_le_el t.1.le (mag_pos _)) q

theorem HasLimit.mul (hf : HasLimit f a L) (hg : HasLimit g a M) :
    HasLimit (mulFun f g) a (L * M) := by
  refine ⟨hf.1, fun ε => ?_⟩
  let r : Rad F := ⟨half ε.val, half_pos ε.property⟩
  apply ((bounded_product_error hf hg r).and
    (bounded_product_error (limit_const D hf.1 M) hf r)).mono
  intro x t
  have p : mag (f x * (g x - M) + M * (f x - L)) < ε.val := error_add t.1 t.2
  rw [times_minus, times_minus, times_comm M, times_comm M L, sub_chain] at p
  exact p

theorem HasLimit.scale (hf : HasLimit f a L) (c : El F) :
    HasLimit (scaleFun c f) a (c * L) := (limit_const D hf.1 c).mul hf

theorem HasLimit.above (hf : HasLimit f a L) (k : M < L) :
    Near D a (fun x => M < f x) := by
  have e : L - (L - M) = M := by
    apply plus_cancel (z := L - M)
    rw [minus_plus, plus_comm M, minus_plus]
  apply (hf.2 ⟨_, (sub_pos_iff _ _).mpr k⟩).mono
  intro x t
  have l : L - (L - M) < f x := (mem_ball.mp t).1
  rwa [e] at l

theorem HasLimit.below (hf : HasLimit f a L) (k : L < M) :
    Near D a (fun x => f x < M) := by
  apply (hf.2 ⟨_, (sub_pos_iff _ _).mpr k⟩).mono
  intro x t
  have l : f x < L + (M - L) := (mem_ball.mp t).2
  rwa [plus_comm, minus_plus] at l

theorem HasLimit.separate (hf : HasLimit f a L) (hg : HasLimit g a M) (k : L < M) :
    Near D a (fun x => f x < g x) := by
  obtain ⟨_, l, r⟩ := between_el k
  exact ((hf.below l).and (hg.above r)).mono fun _ t => lt_trans t.1 t.2

theorem HasLimit.order (em : ∀ p : Prop, p ∨ ¬p) (hf : HasLimit f a L)
    (hg : HasLimit g a M) (k : Near D a (fun x => f x ≤ g x)) : L ≤ M := by
  apply le_of_no_lt em
  intro t
  obtain ⟨_, b, l⟩ := (k.and (hg.separate hf t)).witness hf.1
  exact not_lt_of_ge b l

theorem strict_order_example (F : OrderedFieldData.{u}) :
    ∃ f g : RFun (Set.univ : Set (El F)), HasLimit f 0 0 ∧ HasLimit g 0 0 ∧
      ∀ x : Point (Set.univ : Set (El F)), x.val ≠ 0 → f x < g x := by
  have ha : (0 : El F) ∈ derived Set.univ := open_acc (open_all F) trivial
  refine ⟨fun _ => 0, absFun (fun x => x.val), limit_const _ ha 0, ?_, fun _ h => mag_strict h⟩
  have t := (limit_id _ ha).absolute
  rwa [mag_zero] at t

theorem HasLimit.squeeze (hf : HasLimit f a L) (hg : HasLimit g a L)
    (k : Near D a (fun x => f x ≤ h x ∧ h x ≤ g x)) : HasLimit h a L := by
  refine ⟨hf.1, fun ε => ((hf.2 ε).and ((hg.2 ε).and k)).mono ?_⟩
  intro x t
  exact mem_ball.mpr ⟨lt_of_lt_of_le (mem_ball.mp t.1).1 t.2.2.1,
    lt_of_le_of_lt t.2.2.2 (mem_ball.mp t.2.1).2⟩

end

end TratadoAnalisis.Chapter16
