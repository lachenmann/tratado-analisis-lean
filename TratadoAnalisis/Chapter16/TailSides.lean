import TratadoAnalisis.Chapter16.Center
import TratadoAnalisis.Chapter16.Lateral
import TratadoAnalisis.Chapter16.Reciprocal

/-! §16.6. Las dos direcciones del argumento se reducen al lado derecho de cero. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

variable {d e : Direction} {f : RFun D}

def LeftInfinite (f : RFun D) (a : El F) (d : Direction) :=
  InfiniteAt (restrictFun f (left_sub D a)) a d

def RightInfinite (f : RFun D) (a : El F) (d : Direction) :=
  InfiniteAt (restrictFun f (right_sub D a)) a d

theorem InfiniteAt.restrict (h : InfiniteAt f a d) (k : A ⊆ D) (ha : a ∈ derived A) :
    InfiniteAt (restrictFun f k) a d := by
  refine ⟨ha, fun M => ?_⟩
  obtain ⟨r, hr⟩ := h.2 M
  exact ⟨r, fun x t b => hr ⟨_, k x.property⟩ t b⟩

theorem infinite_same (k : A ⊆ D) (t : D ⊆ A) :
    InfiniteAt (restrictFun f k) a d ↔ InfiniteAt f a d :=
  ⟨fun h => ⟨derived_mono k h.1, fun M =>
    (near_same (P := fun x => Beyond d M (f x)) k t).mp (h.2 M)⟩,
    fun h => h.restrict k (derived_mono t h.1)⟩

theorem inverse_right (D : Set (El F)) (d : Direction) :
    inverseDomain D d ⊆ rightDomain (inverseDomain D d) 0 :=
  fun _ h => ⟨h, inverse_positive h⟩

theorem tail_right_limit (f : RFun D) (h : Unbounded D d) (L : El F) :
    LimitTail f d L ↔ RightLimit (invertArg f d) 0 L :=
  (limit_tail_iff_zero f h L).trans
    (limit_same (right_sub _ _) (inverse_right D d)).symm

theorem tail_right_infinite (f : RFun D) (h : Unbounded D d) (e : Direction) :
    InfiniteTail f d e ↔ RightInfinite (invertArg f d) 0 e :=
  (infinite_tail_iff_zero f h e).trans
    (infinite_same (right_sub _ _) (inverse_right D d)).symm

theorem reciprocal_limits (F : OrderedFieldData.{u}) :
    RightInfinite (rayRecip F .pos) 0 .pos ∧ LimitTail (rayRecip F .pos) .pos 0 ∧
    LeftInfinite (rayRecip F .neg) 0 .neg ∧ LimitTail (rayRecip F .neg) .neg 0 :=
  ⟨(reciprocal_at_zero F .pos).restrict (right_sub _ _)
      (derived_mono (A := ray F .pos) (B := rightDomain (ray F .pos) 0)
        (fun _ h => ⟨h, h⟩) (ray_acc F .pos)),
    reciprocal_at_infinity F .pos,
    (reciprocal_at_zero F .neg).restrict (left_sub _ _)
      (derived_mono (A := ray F .neg) (B := leftDomain (ray F .neg) 0)
        (fun _ h => ⟨h, h⟩) (ray_acc F .neg)),
    reciprocal_at_infinity F .neg⟩

/-- En un intervalo acotado hay acumulación sin colas admisibles. -/
theorem bounded_interval (F : OrderedFieldData.{u}) :
    let U := Chapter15.segment (0 : El F) 1
    (0 : El F) ∈ derived U ∧ ¬ Unbounded U .pos ∧ ¬ Unbounded U .neg := by
  intro U
  refine ⟨?_, ?_, ?_⟩
  · apply acc_iff.mpr
    intro r
    obtain ⟨x, k, t⟩ := (endpoints (pos_one F)).1 r
    exact ⟨x, k, ne_of_gt k.1, t⟩
  · intro h
    obtain ⟨x, k⟩ := h 1
    exact lt_asymm (show x.val < 1 from x.property.2) k
  · intro h
    obtain ⟨x, k⟩ := h 0
    exact lt_asymm (show 0 < x.val from x.property.1) k

end

end TratadoAnalisis.Chapter16
