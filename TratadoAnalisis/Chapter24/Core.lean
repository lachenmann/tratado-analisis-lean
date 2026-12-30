import TratadoAnalisis.Chapter23.Core
import TratadoAnalisis.Chapter18.ClosedInterval

/-! §§24.1–2. Coeficientes, desplazamientos y función suma sobre su dominio exacto. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

def term (A : RealSeq F) (c x : El F) : RealSeq F := fun n => A n * powers (x-c) n
def convergence (A : RealSeq F) (c : El F) := {x | Summable (term A c x)}
def terms (A : RealSeq F) (c : El F) (D : Set (El F)) : FunSeq D :=
  fun n p => term A c p.val n

def powerSum (em : ∀ p : Prop, p ∨ ¬p) (A : RealSeq F) (c : El F) :
    RFun (convergence A c) := fun p => total em (show Summable (term A c p.val) from p.property)

theorem powerSum_spec (em : ∀ p : Prop, p ∨ ¬p) (A : RealSeq F) (c : El F)
    (p : Point (convergence A c)) : SumsTo (term A c p.val) (powerSum em A c p) :=
  sums_total em p.property

theorem powerSum_unique (em : ∀ p : Prop, p ∨ ¬p) {A : RealSeq F}
    (f : RFun (convergence A c)) (h : ∀ p, SumsTo (term A c p.val) (f p)) :
    powerSum em A c = f := funext fun p => (total_iff em p.property).mpr (h p)

theorem center_sum (A : RealSeq F) (c : El F) : SumsTo (term A c c) (A 0) := by
  have t : ∀ n, 0 < n → term A c c n = 0 := by
    rintro (_|n) h
    · exact False.elim ((Nat.lt_irrefl 0) h)
    · unfold term
      rw [sub_same,power_step,times_zero,times_zero]
  have h := finite_sum t
  rw [sums_zero,show term A c c 0 = A 0 from times_one _] at h
  exact h

theorem center_converges (A : RealSeq F) (c : El F) : c ∈ convergence A c :=
  ⟨_,center_sum A c⟩

def distances (A : RealSeq F) (c : El F) :=
  {r | ∃ x ∈ convergence A c, mag (x-c) = r}

def InteriorRadius (A : RealSeq F) (r : El F) :=
  ∃ t, r < mag t ∧ Summable (fun n => A n * powers t n)

def FiniteRadius (A : RealSeq F) (r : El F) :=
  (∀ x, Summable (fun n => A n * powers x n) → mag x ≤ r) ∧
  (∀ t, t < r → InteriorRadius A t)

def InfiniteRadius (A : RealSeq F) := ∀ t, InteriorRadius A t

end

end TratadoAnalisis.Chapter24
