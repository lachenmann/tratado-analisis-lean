import Lean
import TratadoAnalisis.Chapter18.Compactness
import TratadoAnalisis.Chapter12.Characterization

/-! Capítulo 18. Casos límite y dependencias de las pruebas sobre un cuerpo arbitrario. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter14 TratadoAnalisis.Chapter15
open TratadoAnalisis.Chapter16 TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter18
open Foundations.IndexedFamily

section
variable {F : OrderedFieldData.{u}} {K D : Set (El F)} {a b : El F} {f : RFun K}

example : Compact (∅ : Set (El F)) ∧ Connected (∅ : Set (El F)) ∧
    SeqCompact (∅ : Set (El F)) := ⟨compact_empty, connected_empty F, seqCompact_empty⟩

example (x : El F) : Compact {x} ∧ Connected {x} :=
  ⟨compact_singleton x, connected_singleton x⟩

example (h : a < b) : Compact {a, b} ∧ ¬ Connected {a, b} :=
  ⟨(compact_pair a b).1, disconnected_pair h⟩

example (h : a < b) : BoundedDomain (Chapter15.segment a b) ∧ ¬ Compact (Chapter15.segment a b) :=
  open_segment_example h

example (l : List Nat) : ¬ Subcover Set.univ (expanding F) l := expanding_no_subcover F l

example (h : FiniteSet (encode K)) : Compact K := compact_finite h

example (h : Compact K) : ClosedSet K := h.closed

example (em : ∀ p : Prop, p ∨ ¬p) (h : SeqCompact K) : SeqClosed K := h.seqClosed em

example (h : Compact K) (t : Cont f) : Uniform f := heine_cantor h t

example (h : Connected K) (t : Cont f) : Connected (imageSet f) := connected_image t h

example (t : Cont f) (s : D ⊆ K) (h : Connected D) :
    Connected (imageSet (restrictFun f s)) := connected_restrict_image t h s

example (x : El F) : ¬ Connected ({x}ᶜ : Set (El F)) := disconnected_punctured x

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

example (h : Compact K) (t : Cont f) : Compact (imageSet f) := compact_image em h t

example {I g : ZFSet.{u}} (h : Compact K) (k : IsIndexedSetFamily I F.S g)
    (ho : ∀ i, OpenSet (readFamily F k i)) (hc : encode K ⊆ indexedUnion I F.S g) :
    ∃ J : ZFSet.{u}, J ⊆ I ∧ FiniteSet J ∧
      ∀ x ∈ K, ∃ i : {i // i ∈ I}, i.val ∈ J ∧ x ∈ readFamily F k i :=
  h.indexed em k ho hc

example : (0 : El F) ∉ imageSet (signJump em F) := (jump_discontinuous em F).1

-- La misma compacidad en las dos realizaciones del capítulo 12.
example : Compact (closedSegment (0 : El (dedekindData.{u} em)) 1) :=
  compact_closedSegment em (dedekind_completion em).1 _ _

example : Compact (closedSegment (0 : El (cauchyData.{u} em)) 1) :=
  compact_closedSegment em (cauchy_completion em).1 _ _

variable (C : Complete F)
include C

example : ¬ Compact (Set.univ : Set (El F)) := not_compact_univ em C

example : ¬ ∃ r : Rad F, ∀ n, r.val ≤ (eta F n).val := no_common_radius em C

example : Compact K ↔ ClosedSet K ∧ BoundedDomain K := heine_borel em C

example (h : Compact K) : SeqCompact K := h.sequential em C

example (cc : CountableChoice F) : Compact K ↔ SeqCompact K :=
  (sequential_heine_borel em C cc).2

example (h : Compact K) (ne : K.Nonempty) (t : Cont f) :
    ∃ p q : Point K, ∀ x, f p ≤ f x ∧ f x ≤ f q := weierstrass em C h ne t

example : Connected D ↔ Interval D := connected_iff_interval em C

example (hab : a ≤ b) {g : RFun (closedSegment a b)} (hg : Cont g) :
    Uniform g ∧ ∃ p q : Point (closedSegment a b),
      g p ≤ g q ∧ imageSet g = closedSegment (g p) (g q) :=
  ⟨uniform_closedSegment em C hg, closed_segment_range em C hab hg⟩

example (h : a < b) {g : RFun (closedSegment a b)} (hg : Cont g)
    (p : g ⟨a, le_rfl, h.le⟩ < 0) (q : 0 < g ⟨b, h.le, le_rfl⟩) :
    ∃ x : Point (closedSegment a b), x.val ∈ Chapter15.segment a b ∧ g x = 0 :=
  zero_of_sign_change em C h hg (Or.inl ⟨p, q⟩)

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Core", "Finite", "Indexed", "ClosedInterval", "HeineBorel", "Sequential",
    "CompactImage", "Extrema", "HeineCantor", "Connected", "ConnectedImage", "Intermediate",
    "Compactness"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter18." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter18." ++ part).toName do
      throwError "Missing Chapter 18 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 18 module"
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
      if n == ``CountableChoice && !(group.contains ``sequential_heine_borel) then
        throwError "Unexpected countable choice in {group[0]!}"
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
  let conditional := #[``SeqCompact.bounded, ``SeqCompact.closed, ``sequential_heine_borel]
  check (roots.filter fun n => !conditional.contains n) #[]
  check #[``compact_indexed_iff] #[``Compact.indexed, ``lift_subcover, ``finite_subcover_iff, ``FiniteSet.adjoin, ``indexed_union,
    ``Foundations.FunctionInverse.BijectiveTriple, ``Foundations.RelationalFunctions.functionOfRelation_mem]
  check #[``compact_finite] #[``finite_indices, ``compact_list_union, ``compact_singleton]
  check #[``heine_borel] #[``Compact.bounded, ``expanding_covers, ``Compact.closed,
    ``finite_min, ``compact_interval, ``exists_sup, ``Compact.relativeClosed]
  check #[``Compact.sequential] #[``bolzano_weierstrass, ``closed_seq, ``extract_at]
  check #[``seqCompact_graph] #[``graph_extract, ``graph_tends_iff]
  check #[``sequential_heine_borel] #[``CountableChoice, ``under_countable_choice,
    ``Selector.growth, ``SeqCompact.seqClosed, ``numerals_unbounded, ``limit_unique]
  check #[``weierstrass] #[``compact_image, ``compact_extrema, ``closed_sup_mem, ``closed_inf_mem]
  check #[``heine_cantor] #[``control_cover, ``control_pair, ``finite_min]
  check #[``connected_iff_interval] #[``interval_connected, ``gap_separation, ``exists_sup]
  check #[``zero_of_sign_change] #[``intermediate_strict, ``intermediate_value, ``connected_image]
  check #[``closed_segment_graph] #[``imageSet_graph, ``weierstrass, ``interval_image]
  logInfo m!"PASS Chapter 18 dependencies: {roots.size} roots, {modules.size} modules"
