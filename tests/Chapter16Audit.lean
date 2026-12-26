import Lean
import TratadoAnalisis.Chapter16.FunctionLimits
import TratadoAnalisis.Chapter12.Characterization

/-! Capítulo 16. Dominios, grafos, sucesiones, composición y límites por ambos signos. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter15 TratadoAnalisis.Chapter16
open Foundations.FunctionTriple Foundations.FunctionImage

section
variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b L M : El F}
variable {f g h : RFun D} {d e : Direction}

example (ha : a ∈ derived D) : HasLimit (D := D) (fun x => x.val) a a := limit_id D ha

example (ha : Isolated D a) : ¬ HasLimit f a L := no_limit_isolated ha

example (ha : a ∈ derived D) : HasLimit f a L ↔
    ∀ ε : Rad F, ∃ δ : Rad F, imageBall f a δ ⊆ encode (ball L ε) :=
  limit_image_iff ha

example {t : ZFSet.{u}} (ht : IsFunctionTriple (encode D) F.S t) :
    funTriple (readFun ht) = t := triple_read ht

example (k : ∀ x : Point D, x.val ≠ a → f x = g x) :
    HasLimit f a L ↔ HasLimit g a L := change_point k

example (hf : HasLimit f a L) {s : RealSeq F} (hs : Admissible D a s) :
    mapSeq f s hs.inDomain ⟶ᵣ L := hf.sequential s hs

example (hf : HasLimit f a L) (hg : HasLimit g a M) :
    HasLimit (mulFun (addFun f g) (subFun f g)) a ((L+M)*(L-M)) :=
  (hf.add hg).mul (hf.sub hg)

example (hf : HasLimit f a L) (hg : HasLimit g a M) (m : M ≠ 0) :
    a ∈ derived (nonzeroDomain g) ∧ HasLimit (quotientFun f g) a (L * recip M m) :=
  ⟨hg.acc_nonzero m, hf.quotient hg m⟩

example (f g : RFun D) : ∃! t, Represents (quotientFun f g) t :=
  (operation_graphs f g 1).2.2.2.2.2.2

example (hf : HasLimit f a L) (hg : HasLimit g a L)
    (k : Near D a (fun x => f x ≤ h x ∧ h x ≤ g x)) : HasLimit h a L :=
  hf.squeeze hg k

example {v : RFun E} (hf : HasLimit (innerFun f E) a b) (hv : HasLimit v b M)
    (hb : b ∈ E) (k : v ⟨b, hb⟩ ≠ M) :
    HasLimit (composeFun v f) a M ↔ Avoids (innerFun f E) a b :=
  mismatch_iff hf hv hb k

example : effective (zeroFun F) ({0} : Set (El F))ᶜ = ∅ := (empty_effective F).2.2.1

example (hf : HasLimit f a L) : ¬ InfiniteAt f a d := hf.not_infinite d

example (hf : InfiniteAt f a .pos) : ¬ InfiniteAt f a .neg := infinite_at_incompatible hf

example (hf : InfiniteTail f d .pos) : ¬ InfiniteTail f d .neg := infinite_tail_incompatible hf

example (hf : LimitTail f d L) : ¬ InfiniteTail f d e := hf.not_infinite e

example (k : AtTail D d (fun x => f x = g x)) :
    InfiniteTail f d e ↔ InfiniteTail g d e := infinite_tail_congr k

example (hd : Unbounded D .neg) : LimitTail f .neg L ↔ RightLimit (invertArg f .neg) 0 L :=
  tail_right_limit f hd L

example (hd : Unbounded D .pos) : InfiniteTail f .pos .neg ↔
    RightInfinite (invertArg f .pos) 0 .neg := tail_right_infinite f hd .neg

example : LeftInfinite (rayRecip F .neg) 0 .neg ∧ LimitTail (rayRecip F .neg) .neg 0 :=
  (reciprocal_limits F).2.2

example : (0 : El F) ∈ derived (segment (0 : El F) 1) ∧
    ¬ Unbounded (segment (0 : El F) 1) .pos := ⟨(bounded_interval F).1, (bounded_interval F).2.1⟩

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

example (hf : HasLimit f a L) (hg : HasLimit g a M)
    (k : Near D a (fun x => f x ≤ g x)) : L ≤ M := HasLimit.order em hf hg k

example {v : RFun E} (hf : HasLimit (innerFun f E) a b) (hv : HasLimit v b M) :
    HasLimit (composeFun v f) a M ↔ Avoids (innerFun f E) a b ∨ CenterValue v b M :=
  composition_iff em hf hv

example : ¬ HasLimit (composeFun (changedZero em F) (zeroFun F)) 0 0 :=
  (composition_counterexample em F).2.2.2

example : (¬ ∃ L, HasLimit (jump em F) 0 L) ∧
    HasLimit (innerFun (jump em F) (below 1)) 0 0 :=
  ⟨(effective_example em F).1, (effective_example em F).2.1⟩

example (l : a ∈ derived (leftDomain D a)) (r : a ∈ derived (rightDomain D a)) :
    HasLimit f a L ↔ LeftLimit f a L ∧ RightLimit f a L := both_sides em l r

example (l : a ∉ derived (leftDomain D a)) (r : a ∈ derived (rightDomain D a)) :
    HasLimit f a L ↔ RightLimit f a L := right_only em l r

example (l : a ∈ derived (leftDomain D a)) (r : a ∉ derived (rightDomain D a)) :
    HasLimit f a L ↔ LeftLimit f a L := left_only em l r

example (hf : LimitTail f d L) (k : LimitTail f d M) : L = M := LimitTail.unique em hf k

example : a ∉ derived (numeralSet F) := numerals_no_acc em a

example (L : El (dedekindData.{u} em)) : ¬ HasLimit (rationalSign em _) 0 L :=
  rationalSign_no_limit em (dedekind_completion em).1 L

example (L : El (cauchyData.{u} em)) : ¬ HasLimit (rationalSign em _) 0 L :=
  rationalSign_no_limit em (cauchy_completion em).1 L

variable (C : Complete F)
include C

example (ha : a ∈ derived D) : ¬ HasLimit f a L ↔
    ∃ ε : Rad F, ∀ n, (violators f a L ε n).Nonempty := failure_iff em C ha

example (ha : a ∈ derived D) {s : RealSeq F} (hs : Enumerates s D) :
    HasLimit f a L ↔ SequentialLimit f a L := enumerated_criterion em C ha hs

example (ha : a ∈ derived D) (cc : CountableChoice F) :
    HasLimit f a L ↔ SequentialLimit f a L := countable_choice_criterion em C ha cc

example {v : RFun (rationalLine F)} (ha : a ∈ derived (rationalLine F)) :
    HasLimit v a L ↔ SequentialLimit v a L := rational_criterion em C ha

example : Unbounded (numeralSet F) .pos := numerals_unbounded em C

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Core", "Graphs", "Finite", "Pieces", "Sequential", "SequenceGraphs",
    "RationalSign", "Algebra", "Quotient", "Composition", "Center",
    "Lateral", "Branches", "EffectiveExample", "Infinity", "Inversion",
    "Reciprocal", "TailSides", "Numerals", "FunctionLimits"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter16." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter16." ++ part).toName do
      throwError "Missing Chapter 16 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 16 module"
  for n in roots.qsort Name.lt do
    for ax in ← collectAxioms n do
      unless #[`propext, `Quot.sound].contains ax do throwError "{n} uses {ax}"
    elabCommand (← `(#print axioms $(mkIdent n)))
  -- Además de las firmas se inspeccionan los cuerpos de las pruebas locales.
  let check := fun (group required : Array Name) => do
    let mut pending := group
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if visited.contains n then continue
      visited := visited.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let owner := env.header.moduleNames[idx.toNat]!.toString
      if owner.startsWith "Mathlib.Data.Real." || n == `Real || n.toString.startsWith "Real." ||
          owner.startsWith "TratadoAnalisis.Bridges." ||
          (owner.startsWith "TratadoAnalisis.Cauchy." &&
            owner != "TratadoAnalisis.Cauchy.RationalEnumeration") ||
          owner.startsWith "TratadoAnalisis.Comparison." ||
          owner.startsWith "TratadoAnalisis.Chapter7_0010." ||
          owner == "TratadoAnalisis.Chapter12.Characterization" ||
          n == ``Dedekind.Definition.dedekindCutsTA then
        throwError "Unexpected dependency {n} from {owner}"
      if owner.startsWith "TratadoAnalisis." then
        let some decl := env.find? n | throwError "Cannot inspect {n}"
        for dep in decl.getUsedConstantsAsSet do
          pending := pending.push dep
    for n in required do
      unless visited.contains n do throwError "Missing dependency {n} in {group[0]!}"
  check roots #[]

  check #[``triple_limit_iff] #[``triple_read, ``limit_image_iff, ``image_ball_iff]
  check #[``operation_graphs] #[``funTriple_unique, ``funTriple_function, ``funTriple_value,
    ``nonzeroDomain, ``quotientFun]
  check #[``sequential_graph] #[``mapSeq_triple, ``admissible_graph, ``seqInto_function]
  check #[``rational_criterion] #[``enumerated_criterion, ``enumerated_counterexample,
    ``first_violators, ``first_spec, ``least_unique, ``rational_enumeration, ``scale_ball,
    ``squeezed_sequence]
  check #[``countable_choice_criterion] #[``CountableChoice, ``failure_iff, ``violators_admissible]
  check #[``rationalSign_counterexample] #[``rationalSign_no_limit, ``rational_neighbors,
    ``complete_dense, ``enumerated_counterexample]
  check #[``HasLimit.quotient, ``HasLimit.absolute] #[``HasLimit.reciprocal, ``HasLimit.acc_nonzero,
    ``HasLimit.separated, ``reciprocal_error, ``HasLimit.mul, ``HasLimit.bounded, ``reverse_triangle]
  check #[``compose_triple] #[``inner_typed, ``intoPart_function, ``inner_mem]
  check #[``composition_iff] #[``compose_avoiding, ``compose_center, ``avoid_of_mismatch,
    ``full_of_center, ``effective]
  check #[``effective_example] #[``jump_effective, ``jump_restricted, ``jump_example, ``compose_center]
  check #[``jump_change_point] #[``jump_example, ``branches_iff, ``both_sides, ``accumulation_sides,
    ``derived_union, ``active_sides, ``near_of_active, ``HasLimit.unique, ``change_point]
  check #[``tail_right_limit, ``tail_right_infinite] #[``limit_tail_iff_zero,
    ``infinite_tail_iff_zero, ``tail_iff_near, ``inverse_acc, ``inverse_small, ``inverse_beyond,
    ``reciprocal_lt]
  check #[``reciprocal_limits] #[``ray_acc, ``ray_recip_orient, ``inverse_beyond, ``small_recip,
    ``ray_unbounded, ``beyond_threshold, ``reciprocal_lt]
  check #[``numerals_unbounded, ``numerals_no_acc] #[``complete_arch, ``numeral_gap, ``closed_single]
  logInfo m!"PASS Chapter 16 dependencies: {roots.size} roots, {modules.size} modules"
