import Lean
import TratadoAnalisis.Chapter12.Characterization

/-! Capítulo 12. Pruebas de uso y control de las dependencias transitivas de
las declaraciones, incluidos los cuerpos de las demostraciones. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12
open AbstractCompleteness.Manual0008 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.FunctionComposition
open Foundations.FunctionInverse Foundations.FunctionImage
open Naturals.Foundational AbstractCompleteness.NumeralArithmetic
open Integers.Construction Rationals.Construction Rationals.IntegerPrep
open Dedekind.Definition Dedekind.EmbeddingTriple
open Cauchy Cauchy.Chapter09Field
open Comparison

section
variable (E F : OrderedFieldData.{u})

example {m n : ZFSet.{u}} (hm : m ∈ omegaTA) (hn : n ∈ omegaTA)
    {x y : El E} (hx : NumeralValue E.S E.z E.o E.plus m x.val)
    (hy : NumeralValue E.S E.z E.o E.plus n y.val) :
    FunctionValue integersTA E.S (integerCopy E) (intClass (ZFSet.pair m n)) (x - y).val :=
  (integer_factor E (mem_intDomain_iff.mpr ⟨m, n, hm, hn, rfl⟩)).mp
    (theta_numerals E hm hn hx hy)

example {a : ZFSet.{u}} (ha : a ∈ integersTA) :
    ZFSet.pair a (integer QF ha).val ∈ Rationals.Algebra.ratEmbedGraph ∧
      j E (integer QF ha) = integer E ha :=
  ⟨integer_rational_graph ha, j_integer E ha⟩

example {p q v : ZFSet.{u}} (hp : p ∈ intDomain) (hq : q ∈ intDomain) (h : intRel p q) :
    FunctionValue intDomain E.S (theta E) p v ↔
      FunctionValue integersTA E.S (integerCopy E) (intClass q) v :=
  (theta_respects E hp hq h).trans (integer_factor E hq)

example {p q v : ZFSet.{u}} (hp : p ∈ ratDomain) (hq : q ∈ ratDomain) (h : ratRel p q) :
    FunctionValue ratDomain E.S (psi E) p v ↔
      FunctionValue rationalsTA E.S (rationalCopy E) (ratClass q) v :=
  (psi_respects E hp hq h).trans (rational_factor E hq)

example : ∃! g, IsOrderedFieldEmbeddingTriple rationalsTA E.S
    Rationals.Additive.ratZero Rationals.Multiplicative.ratOne E.z E.o
    Rationals.Algebra.RatAdd Rationals.Algebra.RatMul E.plus E.times
    Rationals.OrderDefinition.RatLE E.ord g := unique_rational_embedding E

example {ι : ZFSet.{u}} (h : Completion E ι) :
    ι = rationalCopy E ∧ functionImage rationalsTA E.S ι rationalsTA = prime E :=
  completion_canonical h

example (q : Q.{u}) : lowerTrace (j E q) = rationalSection q.val := trace_rational E q
example (h : Dense E) (q : Q.{u}) (x : El E) (hx : 0 ≤ x) :
    q.val ∈ lowerTrace (x * 0) ↔ q < 0 := by
  rw [trace_product h q hx le_rfl]
  refine ⟨Or.rec id ?_, Or.inl⟩
  rintro ⟨_, s, _, hs, _, mem, _⟩
  exact (not_lt_of_ge ((j_pos E s).mp hs).le ((mem_trace s 0).mp mem)).elim

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

example (e : Complete E) (f : Complete F) (x : El E) :
    FunctionValue E.S F.S (transport E F) x.val (move em e f x).val ∧
    IsSupremum F.S (functionImage rationalsTA F.S (rationalCopy F) (lowerTrace x))
      F.ord (move em e f x).val ∧ lowerTrace (move em e f x) = lowerTrace x :=
  ⟨move_value em e f x, move_sup em e f x, move_trace em e f x⟩

example (e : Complete E) (f : Complete F) :
    IsTwoSidedInverse E.S F.S (transport E F) (transport F E) :=
  transport_two_sided em e f

example (e : Complete E) (f : Complete F) (x : El E) (hx : x ≠ 0) :
    move em e f (recip x hx) = recip (move em e f x) (move_ne_zero em e f hx) :=
  move_recip em e f hx

example {ι κ : ZFSet.{u}} (hE : Completion E ι) (hF : Completion F κ) :
    ∃! t, IsOrderedFieldIsomorphismTriple E.S F.S E.z E.o F.z F.o
      E.plus E.times F.plus F.times E.ord F.ord t ∧
      composeTriple rationalsTA E.S F.S t ι = κ :=
  unique_completion_isomorphism em hE hF

example (h : Complete E) :
    Completion E (rationalCopy E) ∧ Arch E ∧
    ∃! t, IsoOver E (dedekindData em) (rationalCopy E) dedekindEmbeddingFunction t :=
  complete_field_characterization em h

example : phiFunction.{u} = transport (cauchyData em) (dedekindData em) :=
  phi_eq_transport em

example : composeTriple rationalsTA cauchyQuotientTA dedekindCutsTA
    (transport (cauchyData.{u} em) (dedekindData em)) rationalEmbeddingFunction =
    dedekindEmbeddingFunction :=
  (transport_over em (cauchy_completion.{u} em) (dedekind_completion.{u} em)).2
end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Core", "Calculus", "Integers", "Fractions", "Embedding",
    "RationalUniqueness", "Traces", "Transport", "TraceArithmetic", "Uniqueness",
    "Characterization"]
  let mut roots : Array Name := #[]
  let declarations := env.constants.toList.map Prod.fst
  for chapter in modules do
    let some idx := env.getModuleIdx? ("TratadoAnalisis.Chapter12." ++ chapter).toName
      | throwError "Missing module {chapter}"
    let names := declarations.filter fun n => env.getModuleIdxFor? n == some idx
    if names.isEmpty then throwError "Empty module {chapter}"
    for name in names.toArray.qsort Name.lt do
      for axiomName in ← collectAxioms name do
        unless #[`propext, `Quot.sound].contains axiomName do
          throwError "{name} uses {axiomName}"
      elabCommand (← `(#print axioms $(mkIdent name)))
      roots := roots.push name
  -- Además de auditar el conjunto, comprobar que la prueba abstracta no
  -- dependa de los modelos concretos y que §12.8.3 sí utilice §11.9.4.
  for group in #[roots, #[``unique_completion_isomorphism], #[``phi_eq_transport]] do
    let mut pending := group
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      if visited.contains name then continue
      visited := visited.insert name
      let some idx := env.getModuleIdxFor? name | continue
      let owner := env.header.moduleNames[idx.toNat]!.toString
      if owner.startsWith "Mathlib.Data.Real." || name == `Real ||
          name.toString.startsWith "Real." || owner.startsWith "TratadoAnalisis.Bridges." then
        throwError "Unexpected dependency {name} from {owner}"
      if group == #[``unique_completion_isomorphism] then
        if owner.startsWith "TratadoAnalisis.Cauchy." ||
            (owner.startsWith "TratadoAnalisis.Comparison." &&
              name != ``IsOrderedFieldIsomorphismTriple) ||
            name == ``dedekindCutsTA || owner.startsWith "TratadoAnalisis.Chapter7_0010." then
          throwError "Concrete dependency in §12.7.2: {name}"
      if owner.startsWith "TratadoAnalisis." then
        let some decl := env.find? name | throwError "Cannot inspect {name}"
        for dep in decl.getUsedConstantsAsSet do
          pending := pending.push dep
    if group == #[``unique_completion_isomorphism] then
      for n in #[``embedding_eq_canonical, ``rational_image_eq_prime, ``move_sup, ``move_trace,
          ``transport_two_sided, ``trace_sum, ``trace_product, ``ordered_map_trace,
          ``transport_over, ``embedding_eq_transport] do
        unless visited.contains n do throwError "Missing dependency in §12.7.2: {n}"
    if group == #[``phi_eq_transport] then
      for n in #[``canonical_isomorphism, ``isomorphism_iff_transport, ``embedding_eq_transport] do
        unless visited.contains n do throwError "Missing dependency in §12.8.3: {n}"
  logInfo m!"PASS Chapter 12 dependencies: {roots.size} roots, {modules.size} modules"
