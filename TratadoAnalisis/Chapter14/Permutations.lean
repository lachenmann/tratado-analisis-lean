import TratadoAnalisis.Chapter14.Rearrangements

/-! §14.10. Reordenamiento por biyecciones conjuntistas arbitrarias de ω. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionInverse Foundations.FunctionComposition

variable {g : ZFSet.{u}}

def permute (a : RealSeq F) (p : BijectiveTriple omegaTA omegaTA g) : RealSeq F :=
  evaluate (TA_PRO_00014_mem_functionSpace_iff.mpr
    (composeTriple_isFunction p.1.1 (graph_function a)))

theorem permute_graph (a : RealSeq F) (p : BijectiveTriple omegaTA omegaTA g) :
    graph (permute a p) = composeTriple omegaTA omegaTA F.S (graph a) g :=
  graph_evaluate _

theorem permute_at (a : RealSeq F) (p : BijectiveTriple omegaTA omegaTA g) {i j : Nat}
    (h : AtIndex g i j) : permute a p i = a j := by
  have t := term (permute a p) i
  rw [permute_graph] at t
  exact El.ext (functionValue_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction p.1.1 (graph_function a)))
    (natEncode_mem_omegaTA i) t ((composeTriple_value_iff (natEncode_mem_omegaTA i)
      (graph_function a)).mpr ⟨_, natEncode_mem_omegaTA j, h, term a j⟩))

/-- Orientación inversa del puente. Un mapa de índices determina su triple sobre ω. -/
def indexMap (f : Nat → Nat) : ZFSet.{u} :=
  functionOfRelation omegaTA omegaTA (fun i j =>
    ∃ n, i = natEncode n ∧ j = natEncode (f n))

theorem index_function (f : Nat → Nat) : IsFunctionTriple omegaTA omegaTA (indexMap.{u} f) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro i hi
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
  refine ⟨_, ⟨natEncode_mem_omegaTA (f n), n, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, k, e, rfl⟩
  rw [natEncode_injective e]

theorem index_value (f : Nat → Nat) (n : Nat) : AtIndex (indexMap.{u} f) n (f n) :=
  functionOfRelation_value_iff.mpr
    ⟨natEncode_mem_omegaTA n, natEncode_mem_omegaTA (f n), n, rfl, rfl⟩

theorem index_bijective {f : Nat → Nat} (p : Function.Bijective f) :
    BijectiveTriple omegaTA omegaTA (indexMap.{u} f) := by
  refine ⟨⟨index_function f, ?_⟩, index_function f, ?_⟩
  · intro i j t h k
    obtain ⟨_, _, m, rfl, rfl⟩ := functionOfRelation_value_iff.mp h
    obtain ⟨_, _, n, rfl, e⟩ := functionOfRelation_value_iff.mp k
    rw [p.1 (natEncode_injective e)]
  · intro j hj
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hj
    obtain ⟨i, rfl⟩ := p.2 n
    exact ⟨_, natEncode_mem_omegaTA i, index_value f i⟩

theorem permute_index (a : RealSeq F) {f : Nat → Nat} (p : Function.Bijective f) :
    permute a (index_bijective p) = reorder a f :=
  funext fun i => permute_at a (index_bijective p) (index_value f i)

theorem finite_values (p : IsFunctionTriple omegaTA omegaTA g) (m : Nat) :
    ∃ f : Nat → Nat, ∀ i, i ≤ m → AtIndex g i (f i) := by
  have total (i : Nat) : ∃ j, AtIndex g i j := by
    obtain ⟨v, ⟨hv, t⟩, _⟩ := functionValue_exists_unique
      (TA_PRO_00014_mem_functionSpace_iff.mpr p) (natEncode_mem_omegaTA i)
    obtain ⟨j, rfl⟩ := exists_natEncode_eq_of_mem hv
    exact ⟨j, t⟩
  induction m with
  | zero =>
    obtain ⟨j, h⟩ := total 0
    exact ⟨fun _ => j, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact h⟩
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨j, hj⟩ := total (m+1)
    refine ⟨fun i => if i = m+1 then j else f i, fun i hi => ?_⟩
    change AtIndex g i (if i = m+1 then j else f i)
    split
    · next e => exact e.symm ▸ hj
    · exact hf i (by omega)

theorem finite_preimages (p : BijectiveTriple omegaTA omegaTA g) (N : Nat) :
    ∃ M, ∀ j, j ≤ N → ∃ i ≤ M, AtIndex g i j := by
  have total (j : Nat) : ∃ i, AtIndex g i j := by
    obtain ⟨v, hv, t⟩ := p.2.2 _ (natEncode_mem_omegaTA j)
    obtain ⟨i, rfl⟩ := exists_natEncode_eq_of_mem hv
    exact ⟨i,t⟩
  induction N with
  | zero =>
    obtain ⟨i, h⟩ := total 0
    exact ⟨i, fun j hj => ⟨i, le_rfl, by rw [Nat.eq_zero_of_le_zero hj]; exact h⟩⟩
  | succ n ih =>
    obtain ⟨M, k⟩ := ih
    obtain ⟨i, hi⟩ := total (n+1)
    refine ⟨M+i, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with l | rfl
    · obtain ⟨v, hv, e⟩ := k j (by omega)
      exact ⟨v, by omega, e⟩
    · exact ⟨i, by omega, hi⟩

/-- Para cada suma finita basta evaluar la permutación en un prefijo finito. -/
theorem triple_captures (a : RealSeq F) (p : BijectiveTriple omegaTA omegaTA g) :
    Captures a (permute a p) := by
  intro N
  obtain ⟨M, h⟩ := finite_preimages p N
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨f, hf⟩ := finite_values p.1.1 m
  refine ⟨f, ?_, fun i hi => permute_at a p (hf i hi), ?_⟩
  · intro i j hi hj e
    have k := hf i hi
    rw [e] at k
    exact natEncode_injective (p.1.2 k (hf j hj))
  · intro j hj
    obtain ⟨i, hi, t⟩ := h j hj
    exact ⟨i, le_trans hi hm, natEncode_injective (functionValue_unique
      (TA_PRO_00014_mem_functionSpace_iff.mpr p.1.1) (natEncode_mem_omegaTA i)
      (hf i (le_trans hi hm)) t)⟩

theorem triple_rearrangement (p : BijectiveTriple omegaTA omegaTA g) (h : SumsTo a x)
    (k : SumsTo (magnitudes a) y) :
    SumsTo (permute a p) x ∧ SumsTo (magnitudes (permute a p)) y :=
  both_sums (triple_captures a p) h k

end

end TratadoAnalisis.Chapter14
