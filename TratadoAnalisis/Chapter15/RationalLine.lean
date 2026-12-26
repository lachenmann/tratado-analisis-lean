import TratadoAnalisis.Chapter15.Density
import TratadoAnalisis.Chapter15.Subsets
import TratadoAnalisis.Chapter15.Enumerated
import TratadoAnalisis.Cauchy.RationalEnumeration

/-! §§15.8.7, 15.9.3 y 15.9.6–7. Imagen racional, intervalos y aproximantes canónicos. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

open Foundations.FunctionImage Foundations.FunctionSpace Foundations.FunctionTriple
open Rationals.Construction

def rationalLine (F : OrderedFieldData.{u}) : Set (El F) := {x | ∃ q : Q.{u}, j F q = x}

theorem rational_image (F : OrderedFieldData.{u}) : encode (rationalLine F) = rationalImage F := by
  apply ZFSet.ext
  intro v
  constructor
  · intro h
    obtain ⟨x, ⟨q, rfl⟩, rfl⟩ := (ZFSet.mem_sep.mp h).2
    exact mem_functionImage_iff.mpr ⟨(j F q).mem, q.val, q.mem, j_value F q⟩
  · intro h
    obtain ⟨hv, q, hq, e⟩ := mem_functionImage_iff.mp h
    have t := functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (rational_isFunction F))
      hq (rational_spec F hq) e
    exact ZFSet.mem_sep.mpr ⟨hv, j F ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, t⟩

/-- Únicamente se usan los códigos racionales de §10.2. -/
def rationalList (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => j F ⟨Cauchy.rationalEnumeration n, Cauchy.rationalEnumeration_mem n⟩

theorem rational_enumeration (F : OrderedFieldData.{u}) :
    Enumerates (rationalList F) (rationalLine F) := by
  intro x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨n, h⟩ := Cauchy.rationalEnumeration_surjective q.mem
    exact ⟨n, congrArg (j F) (El.ext h)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨_, Cauchy.rationalEnumeration_mem n⟩, rfl⟩

def RationalInterval (V : Set (El F)) :=
  ∃ p q : Q.{u}, p < q ∧ V = segment (j F p) (j F q)

def rationalBasis (F : OrderedFieldData.{u}) := family (@RationalInterval F)

theorem basis_mem : encode A ∈ rationalBasis F ↔ RationalInterval A := mem_family _

theorem basis_open (h : RationalInterval A) : OpenSet A ∧ A.Nonempty := by
  obtain ⟨p, q, l, rfl⟩ := h
  obtain ⟨z, t⟩ := between_el ((j_lt F _ _).mp l)
  exact ⟨open_segment _ _, z, t⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem dense_rationals : DenseSet (rationalLine F) := by
  apply dense_intervals.mpr
  intro x y l
  obtain ⟨q, h⟩ := complete_dense em C x y l
  exact ⟨j F q, h, q, rfl⟩

theorem rational_in_open (k : OpenSet A) (h : A.Nonempty) : ∃ q, j F q ∈ A := by
  obtain ⟨_, a, q, rfl⟩ := dense_meets (dense_rationals em C) _ k h
  exact ⟨q, a⟩

theorem rational_neighborhood (k : OpenSet A) (h : x ∈ A) :
    ∃ V : Set (El F), RationalInterval V ∧ V ⊆ A ∧ x ∈ V := by
  obtain ⟨r, hr⟩ := k x h
  obtain ⟨p, l, m⟩ := complete_dense em C _ _ (sub_small x r.property)
  obtain ⟨q, n, t⟩ := complete_dense em C _ _ (lt_plus x r.property)
  exact ⟨segment (j F p) (j F q), ⟨p, q, (j_lt F _ _).mpr (lt_trans m n), rfl⟩,
    fun _ a => hr (mem_ball.mpr ⟨lt_trans l a.1, lt_trans a.2 t⟩), m, n⟩

theorem open_rational_union (k : OpenSet A) :
    A = unionOf (fun V : {V : Set (El F) // RationalInterval V ∧ V ⊆ A} => V.val) := by
  apply Set.ext
  intro x
  constructor
  · intro a
    obtain ⟨V, h, t, b⟩ := rational_neighborhood em C k a
    exact ⟨⟨V, h, t⟩, b⟩
  · rintro ⟨V, b⟩
    exact V.property.2 b

theorem rational_approximants (k : OpenSet A) (h : x ∈ closure A) :
    ∃ a : RealSeq F, (∀ n, ∃ i, LeastIndex (Hits (rationalList F) (A ∩ rationalLine F) x n) i ∧
      a n = rationalList F i) ∧ (∀ n, a n ∈ A ∩ rationalLine F) ∧ a ⟶ᵣ x := by
  have t : x ∈ closure (A ∩ rationalLine F) := by
    rw [dense_open_inter (dense_rationals em C) k]
    exact h
  have l : A ∩ rationalLine F ⊆ rationalLine F := fun _ a => a.2
  have s := rational_enumeration F
  exact ⟨_, approximate_spec em l s t, fun n => (approximate_hit em l s t n).1,
    approximate_limit em C l s t⟩

theorem seq_open_closure (k : OpenSet A) : seqClosure A = closure A := by
  apply Set.Subset.antisymm seq_sub
  intro x h
  obtain ⟨a, _, b, t⟩ := rational_approximants em C k h
  exact ⟨a, fun n => (b n).1, t⟩

end

end TratadoAnalisis.Chapter15
