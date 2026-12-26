import TratadoAnalisis.Chapter16.Core

/-! §16.2. Criterio secuencial. Una familia de conjuntos de infractores se
convierte en sucesión por mínimos o bajo la hipótesis local de elección. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15
open Naturals.Foundational Foundations.IndexedFamily

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a L : El F}
variable {s e : RealSeq F} {f : RFun D} {ε : Rad F}

def Admissible (D : Set (El F)) (a : El F) (s : RealSeq F) :=
  (∀ n, s n ∈ D \ {a}) ∧ s ⟶ᵣ a

theorem Admissible.inDomain (h : Admissible D a s) (n : Nat) : s n ∈ D := (h.1 n).1

def mapSeq (f : RFun D) (s : RealSeq F) (hs : ∀ n, s n ∈ D) : RealSeq F :=
  fun n => f ⟨s n, hs n⟩

/-- La prueba del límite por sucesiones se aplica bajo la hipótesis
de acumulación del dominio en el punto. -/
def SequentialLimit (f : RFun D) (a L : El F) :=
  ∀ s : RealSeq F, ∀ h : Admissible D a s, mapSeq f s h.inDomain ⟶ᵣ L

theorem HasLimit.sequential (h : HasLimit f a L) : SequentialLimit f a L := by
  intro s hs ε hε
  obtain ⟨δ, k⟩ := h.2 ⟨ε, hε⟩
  obtain ⟨N, t⟩ := hs.2 δ.val δ.property
  exact ⟨N, fun n hn => k ⟨s n, hs.inDomain n⟩ (hs.1 n).2 (t n hn)⟩

def violators (f : RFun D) (a L : El F) (ε : Rad F) (n : Nat) : Set (El F) :=
  {x | ∃ hx : x ∈ D, x ≠ a ∧ x ∈ ball a (eta F n) ∧ ε.val ≤ mag (f ⟨x, hx⟩ - L)}

theorem violators_family (f : RFun D) (a L : El F) (ε : Rad F) :
    IsIndexedSetFamily omegaTA F.S (omegaFamily (violators f a L ε)) := omega_family _

theorem violators_sub (n : Nat) : violators f a L ε n ⊆ D \ {a} := by
  rintro x ⟨hx, k, _⟩
  exact ⟨hx, k⟩

theorem violates_not_tends (h : ∀ n, s n ∈ violators f a L ε n) (hs : ∀ n, s n ∈ D) :
    ¬ mapSeq f s hs ⟶ᵣ L := by
  intro t
  obtain ⟨N, k⟩ := t ε.val ε.property
  obtain ⟨_, _, _, l⟩ := h N
  exact not_lt_of_ge l (k N le_rfl)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em in
theorem violations_of_failure (ha : a ∈ derived D) (h : ¬ HasLimit f a L) :
    ∃ ε : Rad F, ∀ n, (violators f a L ε n).Nonempty := by
  apply recover_prop em
  intro k
  apply h
  refine ⟨ha, fun ε => recover_prop em fun bad => k ⟨ε, fun n => ?_⟩⟩
  apply recover_prop em
  intro empty
  apply bad
  refine ⟨eta F n, fun x hx t => ?_⟩
  exact (split_lt em (mag (f x - L)) ε.val).resolve_right
    fun l => empty ⟨x.val, x.property, hx, t, l⟩

include em C

theorem failure_iff (ha : a ∈ derived D) :
    ¬ HasLimit f a L ↔ ∃ ε : Rad F, ∀ n, (violators f a L ε n).Nonempty := by
  refine ⟨violations_of_failure em ha, ?_⟩
  rintro ⟨ε, k⟩ h
  obtain ⟨δ, t⟩ := h.2 ε
  obtain ⟨n, hn⟩ := scale_ball em C a δ
  obtain ⟨x, hx, p, b, l⟩ := k n
  exact not_lt_of_ge l (t ⟨x, hx⟩ p (hn b))

theorem violators_admissible (h : ∀ n, s n ∈ violators f a L ε n) :
    Admissible D a s := by
  refine ⟨fun n => violators_sub n (h n), squeezed_sequence ?_ (radius_zero em C)⟩
  intro n
  obtain ⟨_, _, k, _⟩ := h n
  exact k

omit C in
theorem first_violators (he : Enumerates e D)
    (h : ∀ n, (violators f a L ε n).Nonempty) :
    ∃ s : RealSeq F, (∀ n, s n ∈ violators f a L ε n) ∧
      ∀ n, ∃ i, LeastIndex (fun j => e j ∈ violators f a L ε n) i ∧ s n = e i := by
  let P := fun n j => e j ∈ violators f a L ε n
  have hits (n) : ∃ i, P n i := by
    obtain ⟨x, t⟩ := h n
    obtain ⟨i, rfl⟩ := (he x).mp (violators_sub n t).1
    exact ⟨i, t⟩
  refine ⟨fun n => firstValue em e (P n) (hits n), ?_, fun n => first_spec em e (P n) (hits n)⟩
  intro n
  obtain ⟨i, hi, k⟩ := first_spec em e (P n) (hits n)
  change firstValue em e (P n) (hits n) ∈ violators f a L ε n
  rw [k]
  exact hi.1

theorem enumerated_counterexample (ha : a ∈ derived D) (he : Enumerates e D)
    (h : ¬ HasLimit f a L) :
    ∃ s : RealSeq F, ∃ hs : Admissible D a s, ¬ mapSeq f s hs.inDomain ⟶ᵣ L := by
  obtain ⟨ε, k⟩ := (failure_iff em C ha).mp h
  obtain ⟨s, t, _⟩ := first_violators em he k
  exact ⟨s, violators_admissible em C t, violates_not_tends t _⟩

theorem enumerated_criterion (ha : a ∈ derived D) (he : Enumerates e D) :
    HasLimit f a L ↔ SequentialLimit f a L := by
  refine ⟨HasLimit.sequential, fun k => recover_prop em fun h => ?_⟩
  obtain ⟨s, hs, p⟩ := enumerated_counterexample em C ha he h
  exact p (k s hs)

theorem countable_choice_criterion (ha : a ∈ derived D) (cc : CountableChoice F) :
    HasLimit f a L ↔ SequentialLimit f a L := by
  refine ⟨HasLimit.sequential, fun k => recover_prop em fun h => ?_⟩
  obtain ⟨ε, t⟩ := (failure_iff em C ha).mp h
  obtain ⟨s, hs⟩ := cc _ t
  have p := violators_admissible em C hs
  exact violates_not_tends hs p.inDomain (k s p)

theorem rational_criterion {g : RFun (rationalLine F)} (ha : a ∈ derived (rationalLine F)) :
    HasLimit g a L ↔ SequentialLimit g a L :=
  enumerated_criterion em C ha (rational_enumeration F)

end

end TratadoAnalisis.Chapter16
