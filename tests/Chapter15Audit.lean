import Lean
import TratadoAnalisis.Chapter15.RealTopology
import TratadoAnalisis.Chapter12.Characterization

/-! Capítulo 15. Casos vacíos, intervalos, grafos y alcance de las
caracterizaciones secuenciales en ambas completaciones. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter15
open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.FunctionImage
open Foundations.IndexedFamily Foundations.RelationalFunctions

section
variable {F : OrderedFieldData.{u}} (x y z : El F) (A B : Set (El F))

example (r : Rad F) : x ∈ ball x r ∧ OpenSet (ball x r) := ⟨center x r, open_ball x r⟩

example (r : Rad F) : x + r.val ∉ ball x r :=
  fun h => lt_irrefl _ (mem_ball.mp h).2

example (r : Rad F) (h : y ∈ ball x r) :
    ball y ⟨r.val - mag (y-x), (sub_pos_iff _ _).mpr h⟩ ⊆ ball x r := subball h

example (h : Neighbor A x) (k : Neighbor B x) : x ∈ interior (A ∩ B) :=
  neighbor_inter h k

example : finiteInter ([] : List (Set (El F))) = Set.univ ∧
    finiteUnion ([] : List (Set (El F))) = ∅ := ⟨rfl, rfl⟩

example (g : ZFSet.{u}) : indexedUnion ∅ F.S g = ∅ ∧ indexedInter ∅ F.S g = F.S :=
  indexedFamily_empty _ _

example {I g : ZFSet.{u}} (h : IsIndexedSetFamily I F.S g)
    (k : ∀ i, OpenSet (readFamily F h i)) : OpenSet (decode F (indexedUnion I F.S g)) :=
  indexed_open h k

example : FunctionValue (ZFSet.powerset F.S) (ZFSet.powerset F.S)
    (onParts (@closure F)) (encode A) (encode (closure A)) := parts_apply closure A

example (s : ZFSet.{u}) (hs : s ⊆ F.S) : encode (decode F s) = s := encode_decode hs

example : interior (closedSegment x x) = ∅ := by
  rw [interior_closed_segment]
  exact empty_by fun t h => lt_asymm (show x < t from h.1) h.2

example (h : x < y) : ¬ OpenSet (leftHalf x y) ∧ ¬ ClosedSet (leftHalf x y) :=
  ⟨not_open_left h, not_closed_left h⟩

example (h : x < y) (k : y < z) :
    ProperSub (interior (closedSegment x y) ∪ interior (closedSegment y z))
      (interior (closedSegment x y ∪ closedSegment y z)) := strict_interior_union h k

example : SeqClosed (∅ : Set (El F)) ∧ SeqOpen (Set.univ : Set (El F)) :=
  ⟨seq_closed_empty F, seq_open_all F⟩

example : x ∈ seqClosure A ↔ ∃ g, GraphTends g x ∧
    functionImage omegaTA F.S g omegaTA ⊆ encode A := seq_image

example (a : RealSeq F) (h : ∀ n, a n ∈ A ∧ a n ≠ x) (t : a ⟶ᵣ x) :
    x ∈ derived A := seq_acc ⟨a, h, t⟩

example (k : OpenSet A) (a : RealSeq F) (t : a ⟶ᵣ x) (h : x ∈ A) :
    Eventual (fun n => a n ∈ A) := open_seq k a x t h

example : CountableChoice F ↔ GraphChoice F := countable_choice_iff F

example : functionImage omegaTA F.S (graph (rationalList F)) omegaTA = rationalImage F :=
  ((enumeration_graph _).mp (rational_enumeration F)).trans (rational_image F)

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

example : interOf (ball x) = {x} ∧ ¬ OpenSet (interOf (ball x)) :=
  ⟨all_balls em x, (finiteness_needed em x).2.1⟩

example : closure A = A ∪ derived A ∧ ClosedSet (derived A) :=
  ⟨closure_decomposition em A, closed_derived em A⟩

example : Isolated {x} x := by
  apply (isolated_iff em).mpr
  rw [derived_single em]
  exact ⟨rfl, fun h => h⟩

example (h : x < y) : derived (Chapter15.segment x y) = closedSegment x y :=
  derived_segment em h

example (h : x < y) : frontier (leftHalf x y) = {x, y} ∧
    frontier (rightHalf x y) = {x, y} :=
  ⟨(left_interval em h).2.2, (right_interval em h).2.2⟩

example : Set.univ = interior A ∪ frontier A ∪ exterior A := (partition_line em A).1

example : frontier (A \ B) ⊆ frontier A ∪ frontier B := frontier_difference em A B

example : seqClosure (A ∪ B) = seqClosure A ∪ seqClosure B := seq_union em A B

example (x : El (dedekindData.{u} em)) : BothSides (rationalLine _) x :=
  rational_sides em (dedekind_completion em).1 x

example (x : El (cauchyData.{u} em)) : BothSides (rationalLine _) x :=
  rational_sides em (cauchy_completion em).1 x

variable (C : Complete F)
include C

example : x ∈ derived A ↔ ∀ n, ∃ y ∈ A, y ≠ x ∧ mag (y-x) < radius F n :=
  derived_scale em C

example (a : RealSeq F) (h : Enumerates a A) :
    x ∈ derived A ↔ x ∈ seqClosure (A \ {x}) := enumerated_acc em C h

example (a : RealSeq F) (h : Enumerates a Aᶜ) : OpenSet A ↔ SeqOpen A :=
  enumerated_open em C h

example (cc : CountableChoice F) : x ∈ frontier A ↔ BothSides A x :=
  (under_countable_choice em C cc A).2.2.1 x

example (a : RealSeq F) : ¬ Function.Surjective a := no_surjection em C a

example (h : OpenSet A) : seqClosure A = closure A := seq_open_closure em C h

example (h : OpenSet A) :
    encode A = ZFSet.sUnion (family (fun V => RationalInterval V ∧ V ⊆ A)) :=
  rational_union_graph em C h

example (h : OpenSet A) (t : x ∈ closure A) :
    ∃ a : RealSeq F, (∀ n, a n ∈ A ∩ rationalLine F) ∧ a ⟶ᵣ x := by
  obtain ⟨a, _, k, l⟩ := rational_approximants em C h t
  exact ⟨a, k, l⟩

example : frontier (rationalLine F) = Set.univ ∧ frontier (rationalLine F)ᶜ = Set.univ :=
  (disjoint_dense em C).2.2.2.2.2

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Balls", "Subsets", "Interior", "Closed", "Families", "Closure",
    "Accumulation", "Frontier", "Intervals", "Operations", "Adjacent", "Scale", "Sequential",
    "Enumerated", "Conditional", "SequenceGraphs", "Uncountable", "Density", "RationalLine",
    "Irrationals", "RealTopology"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter15." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter15." ++ part).toName do
      throwError "Missing Chapter 15 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 15 module"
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
  check #[``topology_operators] #[``parts_function, ``parts_apply, ``functionOfRelation]
  check #[``indexed_open] #[``indexed_union, ``part_value, ``open_unionOf]
  check #[``indexed_closed] #[``indexed_inter, ``closed_interOf]
  check #[``closed_hull] #[``least_closed, ``closed_closure, ``sub_closure]
  check #[``derived_segment] #[``closed_derived, ``endpoints, ``closure_segment]
  check #[``partition_line] #[``closure_parts, ``frontier_diff, ``compl_closure]
  check #[``strict_examples] #[``strict_interior_union, ``strict_frontier_pair,
    ``adjacent_union, ``adjacent_inter, ``segment_sandwich]
  check #[``seq_union] #[``least_selector, ``visits_seq, ``Subsequence.tends]
  check #[``encoded_seq] #[``seq_image, ``graph_tends_iff, ``encode_decode]
  check #[``countable_choice_iff] #[``omega_family, ``omega_read, ``part_eq]
  check #[``under_countable_choice] #[``CountableChoice, ``squeezed_sequence, ``radius_zero]
  check #[``enumerated_acc] #[``seq_covered, ``first_unique, ``least_unique, ``approximate_limit]
  check #[``no_two_enumerations] #[``missing_real, ``thirds, ``avoid_spec, ``interval_point]
  check #[``seq_open_closure] #[``rational_approximants, ``dense_open_inter, ``complete_dense,
    ``Cauchy.rationalEnumeration_surjective, ``least_unique]
  check #[``rational_union_graph] #[``rational_neighborhood, ``complete_dense, ``family_union]
  check #[``disjoint_dense] #[``dense_rationals, ``dense_irrationals, ``exists_irrational,
    ``missing_real, ``translate_irrational]
  check #[``rational_sides] #[``dense_sides, ``translate_enumeration, ``enumerated_closure]
  logInfo m!"PASS Chapter 15 dependencies: {roots.size} roots, {modules.size} modules"
