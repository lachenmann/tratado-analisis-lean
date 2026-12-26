import Lean
import TratadoAnalisis.Chapter17.Continuity
import TratadoAnalisis.Chapter12.Characterization

/-! Capítulo 17. Dominios, criterios de continuidad y radios uniformes. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter14 TratadoAnalisis.Chapter15
open TratadoAnalisis.Chapter16 TratadoAnalisis.Chapter17
open Foundations.FunctionTriple Foundations.FunctionImage
open Foundations.UnaryQuotient (SurjectiveTriple)
open Naturals.Foundational

section
variable {F : OrderedFieldData.{u}} {A D E : Set (El F)} {a : Point D} {x y : El F}
variable {f g : RFun D} {v : RFun E} {n m : Nat}

example (p : Isolated D a.val) :
    ContAt f a ∧ ¬ HasLimit f a.val (f a) := ⟨continuous_isolated p, no_limit_isolated p⟩

example (f : RFun (∅ : Set (El F))) : Uniform f ∧ Cont f :=
  ⟨uniform_empty f, (empty_continuity f).1⟩

example (ε : Rad F) : (f a).val ∈ localImage f a ε := image_contains_center f a ε

example : ContAt f a ↔ ∀ ε : Rad F, ∃ δ : Rad F,
    localImage f a δ ⊆ encode (ball (f a) ε) := continuous_image_iff

example (h : ContAt f a) (k : a.val ∈ derived D) : HasLimit f a.val (f a) := h.limit k

example (h : ContAt f a) (s : RealSeq F) (t : ∀ i, s i ∈ D) (p : s ⟶ᵣ a.val) :
    mapSeq f s t ⟶ᵣ f a := h.sequential s t p

example {g : ZFSet.{u}} (h : SurjectiveTriple omegaTA (encode D) g) :
    ∃ s : RealSeq F, Enumerates s D ∧ seqInto s D = g := enumeration_from_triple h

example (ε : Rad F) (k : Nat) : a.val ∉ contViolators f a ε k :=
  center_not_violator f a ε k

example (h : Isolated D a.val) (s : RealSeq F) (hs : ∀ i, s i ∈ D) (k : s ⟶ᵣ a.val) :
    Eventual (fun i => s i = a.val) := isolated_eventually_constant h hs k

example (h : A ⊆ D) :
    RelativeOpen D A ↔ ∀ p ∈ A, ∃ r : Rad F, D ∩ ball p r ⊆ A := relative_balls h

example (h : Cont f) (k : OpenSet A) : RelativeOpen D (effective f A) :=
  cont_open_iff.mp h A k

example :
    let D := closedSegment (0 : El F) 1
    let V := Chapter15.segment (-1 : El F) (half 1)
    RelativeOpen D (effective (inclusion D) V) ∧ ¬ OpenSet (effective (inclusion D) V) :=
  (relative_inclusion_example F).2.2.2

example (hf : ContAt f a) (hg : ContAt g a) :
    ContAt (absFun (mulFun (subFun f g) (addFun f g))) a :=
  ((hf.sub hg).mul (hf.add hg)).absolute

example (hg : ContAt g a) (k : g a ≠ 0) :
    ∃ r : Rad F, nonzeroDomain g ∩ ball a.val r = D ∩ ball a.val r :=
  (hg.nonzero_domain k).2

example (hf : ContAt f a) (hg : ContAt g a) (k : g a ≠ 0) :
    ContAt (quotientFun f g) ⟨a.val, a.property, k⟩ := hf.quotient hg k

example (hf : Cont f) (hv : Cont v) : Cont (composeFun v f) := hf.compose hv

example (hf : Cont f) (hv : Cont v) (k : ∀ p, f p ∈ E) :
    Cont (D := D) (fun p => v ⟨f p, k p⟩) := hf.compose_all hv k

example (c : Coeffs F m) : readCoeffs (coeff_function c) = c := coeff_read c

example {t : ZFSet.{u}} (h : IsFunctionTriple (coeffDomain m) F.S t) :
    coeffGraph (readCoeffs h) = t ∧ Cont (polynomial (readCoeffs h)) :=
  ⟨(polynomial_from_triple h).1, (polynomial_from_triple h).2.1⟩

example (c : Coeffs F m) : polyTerms c x (m+1) = 0 := poly_tail c x (Nat.lt_succ_self _)

example : powerFun (Set.univ : Set (El F)) 0 ⟨0, trivial⟩ = 1 := rfl

example (c : Coeffs F m) (h : mag x ≤ y) :
    mag (polynomial c ⟨x, trivial⟩) ≤ sums (polyTerms (fun k hk => mag (c k hk)) (y+1)) m :=
  polynomial_bound c h

example (c : Coeffs F 0) : polynomial c = constFun Set.univ (c 0 le_rfl) :=
  polynomial_constant c

example (c : Coeffs F m) (d : Coeffs F n) : Cont (rationalFun c d) :=
  continuous_rational c d

example : nonzeroDomain (polynomial (F := F) (m := 0) (fun _ _ => 0)) = ∅ :=
  zero_denominator

example : Cont (D := Set.univ) (fun p => p.val * p.val - num F 2) := square_minus_two F

example : nonzeroDomain (polynomial (linearCoeffs (-1 : El F))) = ({1} : Set (El F))ᶜ :=
  punctured_domain F

example : funTriple (puncturedQuotient F) ≠ funTriple (polynomial (linearCoeffs (1 : El F))) :=
  (cancellation_distinct F).2

example (hx : 0 ≤ x) (hy : 0 ≤ y) (k : Nat) :
    powers (mag (x-y)) (k+1) ≤ mag (powers x (k+1) - powers y (k+1)) :=
  power_separation hx hy k

example (hf : Uniform f) (k : A ⊆ D) : Uniform (restrictFun f k) ∧ Cont f :=
  ⟨hf.restrict k, hf.cont⟩

example (h : ∀ p q : Point D, mag (f p - f q) ≤ 0 * mag (p.val - q.val)) :
    Uniform f := uniform_of_lipschitz (le_refl _) h

example (hf : Uniform f) (hg : Uniform g) (bf : BoundedFun f) (bg : BoundedFun g) :
    Uniform (mulFun f g) := hf.mul hg bf bg

example (hf : Uniform f) (hg : Uniform g) (bf : BoundedFun f) (sep : Separated g) :
    Uniform (quotientFun f g) := hf.quotient hg bf sep

example (hf : Uniform f) (hv : Uniform v) : Uniform (composeFun v f) := hf.compose hv

example : Cont (squareFun F) ∧ ¬ Uniform (squareFun F) :=
  ⟨continuous_square F, square_not_uniform F⟩

example (h : ∀ t ∈ D, mag t ≤ x) (p q : Point D) :
    mag (p.val * p.val - q.val * q.val) ≤ (x+x) * mag (p.val-q.val) :=
  square_lipschitz h p q

example (k : BoundedDomain D) : Uniform (restrictFun (squareFun F) (Set.subset_univ D)) :=
  uniform_square_restrict k

example : Cont (unitRecip F) ∧ ¬ Uniform (unitRecip F) := (nonuniform_examples F).2

example : ¬ Uniform (reciprocalFun (inclusion (Set.univ : Set (El F)))) :=
  inverse_not_uniform F

example : ¬ Separated (inclusion (unitDomain F)) := unit_not_separated F

example (k : BoundedDomain D) (c : Coeffs F m) :
    BoundedFun (polyPrefix D c m) ∧ Uniform (polyPrefix D c m) :=
  bounded_uniform_polynomial k c

example (k : BoundedDomain D) (c : Coeffs F m) (d : Coeffs F n)
    (sep : Separated (polyPrefix D d n)) :
    Uniform (restrictFun (rationalFun c d) (rational_sub D d)) :=
  (rational_on_bounded k c d sep).2

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

example (f : RFun ({x, y} : Set (El F))) : Cont f := continuous_pair em f

example : HasLimit (changedZero em F) 0 0 ∧ ¬ ContAt (changedZero em F) ⟨0, trivial⟩ :=
  discontinuous_spike em F

example (r : Rad F) :
    mag (changedZero em F ⟨half r.val, trivial⟩ - changedZero em F ⟨0, trivial⟩) = 1 :=
  (spike_witness em r).2

example : ContAt f a ↔ Isolated D a.val ∨ HasLimit f a.val (f a) := continuous_cases em

example : Cont f ↔ ∀ V, ClosedSet V → RelativeClosed D (effective f V) := cont_closed_iff em

example : Uniform (rootFun em (dedekind_completion.{u} em).1 1) :=
  uniform_root em (dedekind_completion em).1 1

example : Uniform (rootFun em (cauchy_completion.{u} em).1 1) :=
  uniform_root em (cauchy_completion em).1 1

variable (C : Complete F)
include C

example : ¬ ContAt f a ↔ ∃ ε : Rad F, ∀ k, (contViolators f a ε k).Nonempty :=
  cont_failure_iff em C

example (s : RealSeq F) (he : Enumerates s D) : ContAt f a ↔ SeqContAt f a :=
  enumerated_continuity em C he

example (cc : CountableChoice F) : ContAt f a ↔ SeqContAt f a :=
  continuity_with_choice em C cc

example {v : RFun (rationalLine F)} {p : Point (rationalLine F)} :
    ContAt v p ↔ SeqContAt v p := rational_continuity em C

example (k : Nat) : ContAt (rootFun em C k) ⟨0, show (0 : El F) ≤ 0 from le_rfl⟩ :=
  continuous_root em C k _

example (k : Nat) (ε : Rad F) (p q : Point (nonnegativeRay F))
    (h : p.val ∈ ball q.val (rootRadius ε k)) :
    rootFun em C k p ∈ ball (rootFun em C k q) ε := root_modulus em C k ε p q h

example : effective (circleRadicand F) (nonnegativeRay F) = closedSegment (-1) 1 ∧
    Cont (composeFun (rootFun em C 1) (circleRadicand F)) :=
  ⟨semicircle_domain F, continuous_semicircle em C⟩

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Core", "Pointwise", "Images", "Sequential", "Relative", "Algebra",
    "TypedSequences", "Polynomials", "Coefficients", "Roots", "UniformAlgebra", "Bounds",
    "Counterexamples", "UniformExamples", "Examples", "Continuity"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter17." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter17." ++ part).toName do
      throwError "Missing Chapter 17 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 17 module"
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
      if n == ``CountableChoice && !(group.contains ``continuity_with_choice) then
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

  check (roots.filter fun n => n != ``continuity_with_choice) #[]
  check #[``triple_continuous_iff] #[``continuous_image_iff, ``local_image_iff,
    ``funTriple_function, ``funTriple_value, ``triple_read]
  check #[``continuous_cases, ``cont_iff_limits] #[``isolated_iff, ``continuous_isolated,
    ``continuous_iff_limit, ``full_of_center, ``ContAt.limit]
  check #[``discontinuous_spike] #[``HasLimit.unique, ``changed_value, ``changed_limit]
  check #[``seqCont_graph] #[``seq_range_iff, ``mapSeq_triple, ``graph_tends_iff]
  check #[``continuity_from_surjection] #[``sequence_from_triple, ``enumeration_from_triple,
    ``seqCont_typed, ``enumerated_continuity, ``output_spec, ``mapSeq_triple]
  check #[``rational_continuity] #[``enumerated_continuity, ``rational_enumeration,
    ``cont_counterexample, ``first_violator_graph, ``first_violators, ``first_spec,
    ``least_unique, ``center_not_violator, ``squeezed_sequence]
  check #[``continuity_with_choice] #[``CountableChoice, ``cont_violations, ``contViolators_eq,
    ``violators_admissible, ``ContAt.sequential]
  check #[``cont_open_graph, ``cont_closed_iff] #[``effective_preimage, ``closed_compl,
    ``cont_open_iff, ``preimage_complement, ``relative_balls, ``relativeAmbient_open]
  check #[``Cont.quotient] #[``Cont.restrict, ``Cont.mul, ``Cont.reciprocal]
  check #[``ContAt.quotient] #[``ContAt.mul, ``ContAt.reciprocal,
    ``ContAt.separated, ``ContAt.bounded, ``ContAt.restrict, ``reciprocal_close, ``mul_close]
  check #[``Cont.compose] #[``ContAt.compose, ``effective]
  check #[``polynomial_from_triple, ``polynomial_graph] #[``coeff_function, ``read_coeff_graph,
    ``funTriple_unique, ``sums, ``powers, ``continuous_polynomial, ``continuous_power]
  check #[``continuous_punctured, ``punctured_value] #[``diff_squares, ``continuous_rational,
    ``Cont.quotient, ``linear_value, ``quadratic_value]
  check #[``continuous_semicircle, ``semicircle_domain] #[``continuous_radical,
    ``Cont.compose, ``continuous_root, ``uniform_root, ``root_modulus, ``power_separation,
    ``root_spec, ``power_reflect]
  check #[``uniform_inclusion, ``uniform_const] #[``uniform_of_lipschitz, ``scaled_error]
  check #[``rational_on_bounded] #[``uniform_rational, ``bounded_uniform_prefix,
    ``bounded_uniform_power, ``BoundedFun.mul, ``Uniform.mul, ``Uniform.quotient,
    ``Uniform.reciprocal, ``Separated.bounded_reciprocal]
  check #[``polynomial_bound] #[``finite_triangle, ``sums_le, ``power_bound, ``power_mag]
  check #[``nonuniform_examples] #[``continuous_square, ``uniform_square_restrict,
    ``square_lipschitz, ``uniform_of_lipschitz, ``continuous_unitRecip, ``square_witness, ``unitRecip_witness]
  logInfo m!"PASS Chapter 17 dependencies: {roots.size} roots, {modules.size} modules"
