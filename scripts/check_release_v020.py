from pathlib import Path
from hashlib import sha256
from collections import Counter
import argparse,re,subprocess,tempfile
ROOT=Path(__file__).resolve().parents[1]
C=ROOT/'certificates/v0.2.0'
GROUPS=[('HIST', 'TratadoAnalisis/Audit.lean', 'certificates/TA-LEAN-0010/AXIOMAS.txt', 833), ('API', 'tests/PublicAPI.lean', 'certificates/v0.1.2/API_AXIOMAS.txt', 25), ('P01', 'tests/Prerequisites.lean', 'certificates/v0.1.2/P01_AXIOMAS.txt', 22), ('P02', 'tests/AbsoluteValue.lean', 'certificates/v0.1.2/P02_AXIOMAS.txt', 21), ('P03', 'tests/CompletenessEquivalences.lean', 'certificates/v0.1.2/P03_AXIOMAS.txt', 29), ('P04', 'tests/NumeralArithmetic.lean', 'certificates/v0.1.2/P04_AXIOMAS.txt', 22), ('A1', 'tests/CauchyA1.lean', 'certificates/v0.2.0/A1_AXIOMAS.txt', 20), ('A2', 'tests/CauchyA2.lean', 'certificates/v0.2.0/A2_AXIOMAS.txt', 62), ('A3', 'tests/CauchyA3.lean', 'certificates/v0.2.0/A3_AXIOMAS.txt', 40), ('A4', 'tests/CauchyA4.lean', 'certificates/v0.2.0/A4_AXIOMAS.txt', 39), ('A5', 'tests/CauchyA5.lean', 'certificates/v0.2.0/A5_AXIOMAS.txt', 26), ('A6', 'tests/CauchyA6.lean', 'certificates/v0.2.0/A6_AXIOMAS.txt', 12), ('A7', 'tests/CauchyA7.lean', 'certificates/v0.2.0/A7_AXIOMAS.txt', 7), ('A8a', 'tests/CauchyA8a.lean', 'certificates/v0.2.0/A8a_AXIOMAS.txt', 37), ('A8b', 'tests/CauchyA8b.lean', 'certificates/v0.2.0/A8b_AXIOMAS.txt', 10), ('A8c', 'tests/CauchyA8c.lean', 'certificates/v0.2.0/A8c_AXIOMAS.txt', 11), ('A8d', 'tests/CauchyA8d.lean', 'certificates/v0.2.0/A8d_AXIOMAS.txt', 14)]
PINS={'certificates/TA-LEAN-0010/AXIOMAS.txt': 'ac6c676c2d9c3246123eb84e2da348b8c4df2bf43e059f4735bcafde865c5dc2', 'certificates/v0.1.2/API_AXIOMAS.txt': '363e29132154998981d4776d4cef5b6abcc9b92d92d1b410a8d9ab30427d90b9', 'certificates/v0.1.2/P01_AXIOMAS.txt': 'b3f0814b25f556c56252e15261509631a0a8da525775a52b30b5402d2b60d29e', 'certificates/v0.1.2/P02_AXIOMAS.txt': '5e5c6103ce9f439f82ee883443db6d141769403c0c74dc4296d9bfca4a039323', 'certificates/v0.1.2/P03_AXIOMAS.txt': 'afadd46a62fa6c1bd36ac014dc0bb21fdb934728a3045f3ebca1a9f09a36b4cf', 'certificates/v0.1.2/P04_AXIOMAS.txt': 'da4d657ee0672d2e8e0ca9a8980515f51889eec0c58e30959b1c68ebdb98fcf4', 'certificates/v0.2.0/A1_AXIOMAS.txt': '0ad47636734734d2ce6f40cab6143fe0f5474143d3aa56aaf13b85b5e837977f', 'certificates/v0.2.0/A1_QUERIES.txt': 'd3ccccb1f4c3b4064aa3f31e6de627303fe72e94e6864b12d0e65ee942349cc5', 'certificates/v0.2.0/A2_AXIOMAS.txt': '973f91473ec6713be203dc52ab5cd191bdccfdcb81c958ab18928902be55884c', 'certificates/v0.2.0/A2_QUERIES.txt': 'fd14e2ecc972f865f416a39aa23e2992a5b8db1724cb429e69fd2631f5c43adc', 'certificates/v0.2.0/A3_AXIOMAS.txt': '09c77f7395cebea0827c92fd1fb8d7b3cfa823cd19a0134f7c049f95ac04ebe6', 'certificates/v0.2.0/A3_QUERIES.txt': '2bde213bc68f65221033bae582f46fa7684402d654b6a7bab7db06a7df7b2057', 'certificates/v0.2.0/A4_AXIOMAS.txt': '805fb3e1e85248ed0be7f1201a5c2b8cba039f229abc15eed5bfe213d2209202', 'certificates/v0.2.0/A4_QUERIES.txt': 'c1aa07f65b51546bd610acfe0dfe51583eb24e04580e65d51781a88b235bd8ee', 'certificates/v0.2.0/A5_AXIOMAS.txt': '1c9d6d8ff89db2eb9766a8d86fbb45242b8fa47f00d236de7981d0390eca2eb7', 'certificates/v0.2.0/A5_QUERIES.txt': '96d22c1ac610d6f2c423d334d60cb4f0deb56ad01c6ff0ff7ad0998da3ba1c2a', 'certificates/v0.2.0/A6_AXIOMAS.txt': '1b4d7c83f29e646dbe59ea0e8654ce4fde9de1f581f373a96a3c768072ce5833', 'certificates/v0.2.0/A6_QUERIES.txt': 'ff8d263b66f749401c818e5f0186a974311c6b8283ad4f6fcd0bf65e5ed4a221', 'certificates/v0.2.0/A7_AXIOMAS.txt': '1f950f4cd63e77ce590117a7416fb77dda8298f809c049b944d75317e06620b6', 'certificates/v0.2.0/A7_QUERIES.txt': 'dcd8eceffef2a84bdbf0cacaa04a515ce06ab57159823d1db0ade082ee5bad6b', 'certificates/v0.2.0/A8a_AXIOMAS.txt': '37dc68e31a11a0146b296ede2057b15e3d34076859699d9276de82b4193b5b97', 'certificates/v0.2.0/A8a_QUERIES.txt': 'd8edae72c44a987e78f48c407803e127cc39f2f179d1bc2039693be5da023698', 'certificates/v0.2.0/A8b_AXIOMAS.txt': 'bbac85192ef37b5b56d0795dcae10f71593d06f336e5f97ab00027501d7c2346', 'certificates/v0.2.0/A8b_QUERIES.txt': '89d8ac8fdd9352c69d39c31f1f03de324c58e01d6a6d7047b07a05085f622dd8', 'certificates/v0.2.0/A8c_AXIOMAS.txt': 'f8f5a2b8b1d80b24f4b4b238be2dd078a36ccf3093c72c6918570e4980391735', 'certificates/v0.2.0/A8c_QUERIES.txt': 'ac4a9d72b441879bec67c81a8f7736118fe83817371147a4dd54091786ccf578', 'certificates/v0.2.0/A8d_AXIOMAS.txt': '37eaadf5701005dd6e3493090c629cc34719d81856f9c79b7f670a6b71410ecb', 'certificates/v0.2.0/A8d_QUERIES.txt': '816a3b7849e73d51f22c3f07881f2975b3770d3e8b87f99ba9d987f6decac93e', 'certificates/TA-LEAN-0010/SHA256SUMS': '70c86f483ba75671dc695f5ae834d255e94aee357ff7932736885f188007fea6', 'certificates/v0.1.1/SHA256SUMS': 'b2acf1ca4b0a31ae05284e55508f0204f07c663138e76644328bca11decf4282', 'certificates/v0.1.2/SHA256SUMS': 'b94479ffa0f7c35b5b0877167ea64a4c2178dfc1c2034d72499475998330bf91', 'certificates/v0.1.2/AXIOMAS.txt': '603b2708f0707c4de16d2aad4689b6c25ef889b5739d211b179ca8e932157acf', 'certificates/v0.2.0/SHA256SUMS': '59ad422c533a6e420e5f60f852689c23bb6d42c62a237bf385c870d01d23b845', 'certificates/v0.2.0/AXIOMAS.txt': 'd2c082787a1e3c1f10323d79d75ed874230990bb3762b71ea750338e3180d3ef', 'certificates/v0.2.0/IMPORTS-LOCALES.txt': '549dcad050bac3b473d2708af7c3224839e2f4f30a091b8a6900772477f4a35d'}
STRICT=['TratadoAnalisis/Cauchy/Bisection.lean', 'TratadoAnalisis/Cauchy/BisectionInvariants.lean', 'TratadoAnalisis/Cauchy/BisectionWidths.lean', 'TratadoAnalisis/Cauchy/BoundedSequences.lean', 'TratadoAnalisis/Cauchy/CauchySequences.lean', 'TratadoAnalisis/Cauchy/ConvergentIsCauchy.lean', 'TratadoAnalisis/Cauchy/RationalConvergence.lean', 'TratadoAnalisis/Cauchy/SequentialIncompleteness.lean']
CONFIG={'lean-toolchain','lakefile.toml','lake-manifest.json'}
# Explicit additions checked by the current CI outside the frozen C08 snapshot.
POST_C08_SOURCES={
 'TratadoAnalisis/Cauchy.lean',
 'TratadoAnalisis/Cauchy/Equivalence.lean',
 'TratadoAnalisis/Cauchy/Quotient.lean',
 'TratadoAnalisis/Cauchy/Ring.lean',
 'TratadoAnalisis/Cauchy/Inverse.lean',
 'TratadoAnalisis/Cauchy/Order.lean',
 'TratadoAnalisis/Cauchy/RationalEmbedding.lean',
 'TratadoAnalisis/Cauchy/OrderedField.lean',
 'TratadoAnalisis/Cauchy/InternalCauchy.lean',
 'TratadoAnalisis/Cauchy/RationalEnumeration.lean',
 'TratadoAnalisis/Cauchy/RationalApproximants.lean',
 'TratadoAnalisis/Cauchy/RationalScale.lean',
 'TratadoAnalisis/Cauchy/Diagonal.lean',
 'TratadoAnalisis/Cauchy/Convergence.lean',
 'TratadoAnalisis/Cauchy/SequentialCompleteness.lean',
 'TratadoAnalisis/Cauchy/Algebra.lean',
 'TratadoAnalisis/Cauchy/Archimedean.lean',
 'TratadoAnalisis/Cauchy/NestedIntervals.lean',
 'TratadoAnalisis/Cauchy/SupremumBoundary.lean',
 'TratadoAnalisis/Cauchy/BisectionCompletion.lean',
 'tests/CauchySupremumAudit.lean',
 'TratadoAnalisis/Cauchy/OrderedCompletion.lean',
 'TratadoAnalisis/Cauchy/Density.lean',
 'tests/CauchyCompletionAudit.lean',
 'tests/CauchyPublicAPI.lean',
 'TratadoAnalisis/Foundations/UniqueRuleFunction.lean',
 'TratadoAnalisis/Foundations/QuotientPartition.lean',
 'tests/QuotientPartitionAudit.lean',
 'TratadoAnalisis/Foundations/BinaryQuotient.lean',
 'tests/UniqueRuleFunctionAudit.lean',
 'tests/BinaryQuotientAudit.lean',
 'TratadoAnalisis/Foundations/IndexedFamily.lean',
 'tests/IndexedFamilyAudit.lean',
 'TratadoAnalisis/Foundations/FunctionComposition.lean',
 'TratadoAnalisis/Foundations/UnaryQuotient.lean',
 'tests/UnaryQuotientAudit.lean',
 'TratadoAnalisis/Foundations/FunctionInverse.lean',
 'tests/FunctionInverseAudit.lean',
 'TratadoAnalisis/Foundations/FunctionImage.lean',
 'tests/FunctionImageAudit.lean',
 'TratadoAnalisis/Naturals/IndexedRecursion.lean',
 'tests/IndexedRecursionAudit.lean',
 'TratadoAnalisis/Naturals/Chapter01Foundations.lean',
 'TratadoAnalisis/Naturals/Chapter01Arithmetic.lean',
 'TratadoAnalisis/Naturals/Chapter01Order.lean',
 'TratadoAnalisis/Naturals/Chapter01OrderedLaws.lean',
 'tests/Chapter01Audit.lean',
 'TratadoAnalisis/Integers/Chapter02Arithmetic.lean',
 'TratadoAnalisis/Integers/Chapter02Embedding.lean',
 'TratadoAnalisis/Integers/Chapter02Representatives.lean',
 'tests/Chapter02Audit.lean',
 'TratadoAnalisis/Rationals/Chapter03Embedding.lean',
 'TratadoAnalisis/Rationals/Chapter03Operations.lean',
 'TratadoAnalisis/Rationals/Chapter03Parity.lean',
 'tests/Chapter03Audit.lean',
 'TratadoAnalisis/Abstract/Chapter04Archimedean.lean',
 'TratadoAnalisis/Abstract/Chapter04Completion.lean',
 'TratadoAnalisis/Abstract/Chapter04Field.lean',
 'TratadoAnalisis/Abstract/Chapter04Intervals.lean',
 'tests/Chapter04Audit.lean',
 'TratadoAnalisis/Dedekind/Chapter05AlphaTwo.lean',
 'TratadoAnalisis/Dedekind/Chapter05Embedding.lean',
 'TratadoAnalisis/Dedekind/Chapter05RationalSection.lean',
 'tests/Chapter05Audit.lean',
 'TratadoAnalisis/Dedekind/Chapter06Additive.lean',
 'TratadoAnalisis/Dedekind/Chapter06Embedding.lean',
 'TratadoAnalisis/Dedekind/Chapter06Multiplicative.lean',
 'tests/Chapter06Audit.lean',
 'TratadoAnalisis/Dedekind/Chapter07Completion.lean',
 'TratadoAnalisis/Dedekind/Chapter07CutPosition.lean',
 'TratadoAnalisis/Dedekind/Chapter07Supremum.lean',
 'tests/Chapter07Audit.lean',
 'TratadoAnalisis/Cauchy/Chapter08Bisection.lean',
 'TratadoAnalisis/Cauchy/Chapter08EffectiveModuli.lean',
 'TratadoAnalisis/Cauchy/Chapter08FractionCodes.lean',
 'TratadoAnalisis/Cauchy/Chapter08Width.lean',
 'tests/Chapter08Audit.lean',
 'TratadoAnalisis/Cauchy/Chapter09Field.lean',
 'TratadoAnalisis/Cauchy/Chapter09Inverse.lean',
 'TratadoAnalisis/Cauchy/Chapter09NullSequences.lean',
 'TratadoAnalisis/Cauchy/Chapter09Order.lean',
 'TratadoAnalisis/Cauchy/Chapter09Quotient.lean',
 'TratadoAnalisis/Cauchy/Chapter09SafeReciprocal.lean',
 'TratadoAnalisis/Cauchy/Chapter09Tails.lean',
 'tests/Chapter09Audit.lean',
 'TratadoAnalisis/Cauchy/Chapter10Absolute.lean',
 'TratadoAnalisis/Cauchy/Chapter10Bisection.lean',
 'TratadoAnalisis/Cauchy/Chapter10Completion.lean',
 'TratadoAnalisis/Cauchy/Chapter10Density.lean',
 'TratadoAnalisis/Cauchy/Chapter10Diagonal.lean',
 'TratadoAnalisis/Cauchy/Chapter10EffectiveDiagonal.lean',
 'TratadoAnalisis/Cauchy/Chapter10Enumeration.lean',
 'TratadoAnalisis/Cauchy/Chapter10Numerals.lean',
 'TratadoAnalisis/Cauchy/Chapter10Selector.lean',
 'tests/Chapter10Audit.lean',
 'TratadoAnalisis/Comparison/Addition.lean',
 'TratadoAnalisis/Comparison/BoundarySelector.lean',
 'TratadoAnalisis/Comparison/Bounds.lean',
 'TratadoAnalisis/Comparison/Descent.lean',
 'TratadoAnalisis/Comparison/Isomorphism.lean',
 'TratadoAnalisis/Comparison/Lower.lean',
 'TratadoAnalisis/Comparison/Multiplication.lean',
 'TratadoAnalisis/Comparison/Order.lean',
 'TratadoAnalisis/Comparison/Positive.lean',
 'TratadoAnalisis/Comparison/Rationals.lean',
 'TratadoAnalisis/Comparison/Surjectivity.lean',
 'TratadoAnalisis/Comparison/Trace.lean',
 'tests/Chapter11Audit.lean',
 'TratadoAnalisis/Chapter12/Calculus.lean',
 'TratadoAnalisis/Chapter12/Characterization.lean',
 'TratadoAnalisis/Chapter12/Core.lean',
 'TratadoAnalisis/Chapter12/Embedding.lean',
 'TratadoAnalisis/Chapter12/Fractions.lean',
 'TratadoAnalisis/Chapter12/Integers.lean',
 'TratadoAnalisis/Chapter12/RationalUniqueness.lean',
 'TratadoAnalisis/Chapter12/TraceArithmetic.lean',
 'TratadoAnalisis/Chapter12/Traces.lean',
 'TratadoAnalisis/Chapter12/Transport.lean',
 'TratadoAnalisis/Chapter12/Uniqueness.lean',
 'tests/Chapter12Audit.lean',
 'TratadoAnalisis/Chapter13/Arithmetic.lean',
 'TratadoAnalisis/Chapter13/Bisection.lean',
 'TratadoAnalisis/Chapter13/Bolzano.lean',
 'TratadoAnalisis/Chapter13/CauchyCriterion.lean',
 'TratadoAnalisis/Chapter13/Estimates.lean',
 'TratadoAnalisis/Chapter13/Eventually.lean',
 'TratadoAnalisis/Chapter13/Examples.lean',
 'TratadoAnalisis/Chapter13/Extraction.lean',
 'TratadoAnalisis/Chapter13/Extrema.lean',
 'TratadoAnalisis/Chapter13/ExtremeLimits.lean',
 'TratadoAnalisis/Chapter13/Limits.lean',
 'TratadoAnalisis/Chapter13/Monotone.lean',
 'TratadoAnalisis/Chapter13/RealSequences.lean',
 'TratadoAnalisis/Chapter13/Selectors.lean',
 'TratadoAnalisis/Chapter13/Sequences.lean',
 'TratadoAnalisis/Chapter13/Visits.lean',
 'tests/Chapter13Audit.lean',
 'TratadoAnalisis/Chapter14/Absolute.lean',
 'TratadoAnalisis/Chapter14/Blocks.lean',
 'TratadoAnalisis/Chapter14/Boundary.lean',
 'TratadoAnalisis/Chapter14/Comparison.lean',
 'TratadoAnalisis/Chapter14/Condensation.lean',
 'TratadoAnalisis/Chapter14/FiniteRanges.lean',
 'TratadoAnalisis/Chapter14/Geometric.lean',
 'TratadoAnalisis/Chapter14/Leibniz.lean',
 'TratadoAnalisis/Chapter14/Permutations.lean',
 'TratadoAnalisis/Chapter14/PowerBounds.lean',
 'TratadoAnalisis/Chapter14/Ratio.lean',
 'TratadoAnalisis/Chapter14/RealSeries.lean',
 'TratadoAnalisis/Chapter14/Rearrangements.lean',
 'TratadoAnalisis/Chapter14/Remainders.lean',
 'TratadoAnalisis/Chapter14/RootLimits.lean',
 'TratadoAnalisis/Chapter14/RootMap.lean',
 'TratadoAnalisis/Chapter14/RootTest.lean',
 'TratadoAnalisis/Chapter14/Roots.lean',
 'TratadoAnalisis/Chapter14/Series.lean',
 'TratadoAnalisis/Chapter14/Shuffle.lean',
 'tests/Chapter14Audit.lean',
 'TratadoAnalisis/Chapter15/Accumulation.lean',
 'TratadoAnalisis/Chapter15/Adjacent.lean',
 'TratadoAnalisis/Chapter15/Balls.lean',
 'TratadoAnalisis/Chapter15/Closed.lean',
 'TratadoAnalisis/Chapter15/Closure.lean',
 'TratadoAnalisis/Chapter15/Conditional.lean',
 'TratadoAnalisis/Chapter15/Density.lean',
 'TratadoAnalisis/Chapter15/Enumerated.lean',
 'TratadoAnalisis/Chapter15/Families.lean',
 'TratadoAnalisis/Chapter15/Frontier.lean',
 'TratadoAnalisis/Chapter15/Interior.lean',
 'TratadoAnalisis/Chapter15/Intervals.lean',
 'TratadoAnalisis/Chapter15/Irrationals.lean',
 'TratadoAnalisis/Chapter15/Operations.lean',
 'TratadoAnalisis/Chapter15/RationalLine.lean',
 'TratadoAnalisis/Chapter15/RealTopology.lean',
 'TratadoAnalisis/Chapter15/Scale.lean',
 'TratadoAnalisis/Chapter15/SequenceGraphs.lean',
 'TratadoAnalisis/Chapter15/Sequential.lean',
 'TratadoAnalisis/Chapter15/Subsets.lean',
 'TratadoAnalisis/Chapter15/Uncountable.lean',
 'tests/Chapter15Audit.lean',
 'TratadoAnalisis/Chapter16/Algebra.lean',
 'TratadoAnalisis/Chapter16/Branches.lean',
 'TratadoAnalisis/Chapter16/Center.lean',
 'TratadoAnalisis/Chapter16/Composition.lean',
 'TratadoAnalisis/Chapter16/Core.lean',
 'TratadoAnalisis/Chapter16/EffectiveExample.lean',
 'TratadoAnalisis/Chapter16/Finite.lean',
 'TratadoAnalisis/Chapter16/FunctionLimits.lean',
 'TratadoAnalisis/Chapter16/Graphs.lean',
 'TratadoAnalisis/Chapter16/Infinity.lean',
 'TratadoAnalisis/Chapter16/Inversion.lean',
 'TratadoAnalisis/Chapter16/Lateral.lean',
 'TratadoAnalisis/Chapter16/Numerals.lean',
 'TratadoAnalisis/Chapter16/Pieces.lean',
 'TratadoAnalisis/Chapter16/Quotient.lean',
 'TratadoAnalisis/Chapter16/RationalSign.lean',
 'TratadoAnalisis/Chapter16/Reciprocal.lean',
 'TratadoAnalisis/Chapter16/SequenceGraphs.lean',
 'TratadoAnalisis/Chapter16/Sequential.lean',
 'TratadoAnalisis/Chapter16/TailSides.lean',
 'tests/Chapter16Audit.lean',
 'TratadoAnalisis/Chapter17/Algebra.lean',
 'TratadoAnalisis/Chapter17/Bounds.lean',
 'TratadoAnalisis/Chapter17/Coefficients.lean',
 'TratadoAnalisis/Chapter17/Continuity.lean',
 'TratadoAnalisis/Chapter17/Core.lean',
 'TratadoAnalisis/Chapter17/Counterexamples.lean',
 'TratadoAnalisis/Chapter17/Examples.lean',
 'TratadoAnalisis/Chapter17/Images.lean',
 'TratadoAnalisis/Chapter17/Pointwise.lean',
 'TratadoAnalisis/Chapter17/Polynomials.lean',
 'TratadoAnalisis/Chapter17/Relative.lean',
 'TratadoAnalisis/Chapter17/Roots.lean',
 'TratadoAnalisis/Chapter17/Sequential.lean',
 'TratadoAnalisis/Chapter17/TypedSequences.lean',
 'TratadoAnalisis/Chapter17/UniformAlgebra.lean',
 'TratadoAnalisis/Chapter17/UniformExamples.lean',
 'tests/Chapter17Audit.lean',
 'TratadoAnalisis/Chapter18/ClosedInterval.lean',
 'TratadoAnalisis/Chapter18/CompactImage.lean',
 'TratadoAnalisis/Chapter18/Compactness.lean',
 'TratadoAnalisis/Chapter18/Connected.lean',
 'TratadoAnalisis/Chapter18/ConnectedImage.lean',
 'TratadoAnalisis/Chapter18/Core.lean',
 'TratadoAnalisis/Chapter18/Extrema.lean',
 'TratadoAnalisis/Chapter18/Finite.lean',
 'TratadoAnalisis/Chapter18/HeineBorel.lean',
 'TratadoAnalisis/Chapter18/HeineCantor.lean',
 'TratadoAnalisis/Chapter18/Indexed.lean',
 'TratadoAnalisis/Chapter18/Intermediate.lean',
 'TratadoAnalisis/Chapter18/Sequential.lean',
 'tests/Chapter18Audit.lean',
 'TratadoAnalisis/Chapter19/Algebra.lean',
 'TratadoAnalisis/Chapter19/Approximation.lean',
 'TratadoAnalisis/Chapter19/Core.lean',
 'TratadoAnalisis/Chapter19/Differentiation.lean',
 'TratadoAnalisis/Chapter19/Examples.lean',
 'TratadoAnalisis/Chapter19/Gap.lean',
 'TratadoAnalisis/Chapter19/Inverse.lean',
 'TratadoAnalisis/Chapter19/Lateral.lean',
 'TratadoAnalisis/Chapter19/Rules.lean',
 'tests/Chapter19Audit.lean',
 'TratadoAnalisis/Chapter20/Cauchy.lean',
 'TratadoAnalisis/Chapter20/Darboux.lean',
 'TratadoAnalisis/Chapter20/Discontinuous.lean',
 'TratadoAnalisis/Chapter20/Examples.lean',
 'TratadoAnalisis/Chapter20/Fermat.lean',
 'TratadoAnalisis/Chapter20/Lagrange.lean',
 'TratadoAnalisis/Chapter20/Lipschitz.lean',
 'TratadoAnalisis/Chapter20/MeanValue.lean',
 'TratadoAnalisis/Chapter20/Mesh.lean',
 'TratadoAnalisis/Chapter20/Monotone.lean',
 'TratadoAnalisis/Chapter20/Remainder.lean',
 'TratadoAnalisis/Chapter20/Ridge.lean',
 'TratadoAnalisis/Chapter20/Rolle.lean',
 'TratadoAnalisis/Chapter20/Taylor.lean',
 'TratadoAnalisis/Chapter20/TaylorPieces.lean',
 'tests/Chapter20Audit.lean',
 'TratadoAnalisis/Chapter21/Algebra.lean',
 'TratadoAnalisis/Chapter21/Comparison.lean',
 'TratadoAnalisis/Chapter21/Continuity.lean',
 'TratadoAnalisis/Chapter21/Core.lean',
 'TratadoAnalisis/Chapter21/Criterion.lean',
 'TratadoAnalisis/Chapter21/Darboux.lean',
 'TratadoAnalisis/Chapter21/Exact.lean',
 'TratadoAnalisis/Chapter21/ExactAlgebra.lean',
 'TratadoAnalisis/Chapter21/Examples.lean',
 'TratadoAnalisis/Chapter21/Intervals.lean',
 'TratadoAnalisis/Chapter21/Mesh.lean',
 'TratadoAnalisis/Chapter21/Monotone.lean',
 'TratadoAnalisis/Chapter21/Nodes.lean',
 'TratadoAnalisis/Chapter21/PartitionCodes.lean',
 'TratadoAnalisis/Chapter21/Partitions.lean',
 'TratadoAnalisis/Chapter21/Refinement.lean',
 'TratadoAnalisis/Chapter21/Riemann.lean',
 'TratadoAnalisis/Chapter21/Tagged.lean',
 'TratadoAnalisis/Chapter21/Variation.lean',
 'tests/Chapter21Audit.lean',
 'TratadoAnalisis/Chapter22/Accumulation.lean',
 'TratadoAnalisis/Chapter22/Calculus.lean',
 'TratadoAnalisis/Chapter22/Examples.lean',
 'TratadoAnalisis/Chapter22/Fundamental.lean',
 'TratadoAnalisis/Chapter22/Newton.lean',
 'TratadoAnalisis/Chapter22/Parts.lean',
 'TratadoAnalisis/Chapter22/Step.lean',
 'TratadoAnalisis/Chapter22/Substitution.lean',
 'tests/Chapter22Audit.lean',
 'TratadoAnalisis/Chapter23/Continuity.lean',
 'TratadoAnalisis/Chapter23/Core.lean',
 'TratadoAnalisis/Chapter23/Darboux.lean',
 'TratadoAnalisis/Chapter23/DerivativeExamples.lean',
 'TratadoAnalisis/Chapter23/Differentiation.lean',
 'TratadoAnalisis/Chapter23/Examples.lean',
 'TratadoAnalisis/Chapter23/FunctionSeries.lean',
 'TratadoAnalisis/Chapter23/Graphs.lean',
 'TratadoAnalisis/Chapter23/Integration.lean',
 'TratadoAnalisis/Chapter23/Majorant.lean',
 'TratadoAnalisis/Chapter23/Series.lean',
 'TratadoAnalisis/Chapter23/Triangles.lean',
 'tests/Chapter23Audit.lean',
 'TratadoAnalisis/Chapter24/Analytic.lean',
 'TratadoAnalisis/Chapter24/Boundary.lean',
 'TratadoAnalisis/Chapter24/Core.lean',
 'TratadoAnalisis/Chapter24/Derivative.lean',
 'TratadoAnalisis/Chapter24/Entire.lean',
 'TratadoAnalisis/Chapter24/Flat.lean',
 'TratadoAnalisis/Chapter24/FlatBase.lean',
 'TratadoAnalisis/Chapter24/FlatLimit.lean',
 'TratadoAnalisis/Chapter24/Growth.lean',
 'TratadoAnalisis/Chapter24/Hadamard.lean',
 'TratadoAnalisis/Chapter24/Integral.lean',
 'TratadoAnalisis/Chapter24/Iterates.lean',
 'TratadoAnalisis/Chapter24/Monomials.lean',
 'TratadoAnalisis/Chapter24/PowerSeries.lean',
 'TratadoAnalisis/Chapter24/Primitive.lean',
 'TratadoAnalisis/Chapter24/Radius.lean',
 'TratadoAnalisis/Chapter24/RadiusExamples.lean',
 'TratadoAnalisis/Chapter24/Smooth.lean',
 'TratadoAnalisis/Chapter24/Uniform.lean',
 'TratadoAnalisis/Chapter24/UniformExample.lean',
 'tests/Chapter24Audit.lean',
 'TratadoAnalisis/Foundations/SetRelations.lean',
 'tests/SetRelationsAudit.lean',
 'TratadoAnalisis/Chapter0/ElementarySets.lean',
 'tests/ElementarySetsAudit.lean',
 'TratadoAnalisis/Chapter0/SetOrders.lean',
 'tests/SetOrdersAudit.lean',
 'TratadoAnalisis/Chapter0/FunctionManuscriptBridges.lean',
 'tests/FunctionManuscriptBridgesAudit.lean',
 'TratadoAnalisis/Chapter0/RelationManuscriptBridges.lean',
 'tests/RelationManuscriptBridgesAudit.lean',
 'TratadoAnalisis/Integers/Trichotomy.lean',
 'tests/IntegerTrichotomyAudit.lean',
 'TratadoAnalisis/Rationals/ExecutableTrichotomy.lean',
 'tests/RationalTrichotomyAudit.lean',
 'TratadoAnalisis/Abstract/ReverseTriangle.lean',
 'tests/ReverseTriangleAudit.lean',
 'TratadoAnalisis/Abstract/CompletenessFourWays.lean',
 'tests/CompletenessFourWaysAudit.lean',
}
CURRENT_STRICT=sorted(POST_C08_SOURCES-{'tests/CauchySupremumAudit.lean','tests/CauchyCompletionAudit.lean'})

def need(ok,msg):
 if not ok:raise RuntimeError(msg)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def manifest(p):
 d={}
 for l in p.read_text(encoding='utf-8-sig').splitlines():
  h,n=l.split('  ',1);need(n not in d and re.fullmatch('[0-9a-fA-F]{64}',h) and not Path(n).is_absolute() and '..' not in Path(n).parts,'Invalid manifest');d[n]=h.lower()
 return d
def baseline(p):
 d={}
 for l in p.read_text(encoding='utf-8-sig').splitlines():
  n,a=l.split('|',1);need(n not in d,'Duplicate baseline');d[n]=() if a=='<none>' else tuple(sorted(a.split(',')))
 return d
def logs(p):
 d={}
 for n,a in re.findall(r"(?m)^'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on (?:any )?axioms)[ \t]*\r?$",p.read_text(encoding='utf-8-sig')):
  need(n not in d,'Duplicate audit output: '+n);d[n]=tuple(sorted(x.strip() for x in a.split(',') if x.strip()))
 return d
def static():
 need(len({strict_log_name(n) for n in STRICT+CURRENT_STRICT})==len(STRICT+CURRENT_STRICT),'Duplicate strict log name')
 for n,h in PINS.items():need(digest(ROOT/n)==h,'Certificate changed: '+n)
 m=manifest(C/'SHA256SUMS');old=manifest(ROOT/'certificates/v0.1.2/SHA256SUMS');need(len(m)==185 and len(old)==159 and all(m.get(n)==h for n,h in old.items()),'Historical source regression')
 tracked=subprocess.check_output(['git','ls-files','-z'],cwd=ROOT).decode('utf-8').split('\0');need({n for n in tracked if n.endswith('.lean') or n in CONFIG}==set(m)|POST_C08_SOURCES,'Source inventory mismatch')
 for n,h in m.items():need(digest(ROOT/n)==h,'Source changed: '+n)
 pending=['TratadoAnalisis.Foundations.FunctionSpace','TratadoAnalisis.Foundations.RelationalFunctions','TratadoAnalisis.Rationals.AbsoluteValue']+[n[:-5].replace('/','.') for n in m if n.startswith('TratadoAnalisis/Cauchy/') and n.endswith('.lean')];seen=set()
 while pending:
  n=pending.pop()
  if n in seen:continue
  need(n!='TratadoAnalisis' and not n.startswith(('TratadoAnalisis.Dedekind','TratadoAnalisis.Abstract','TratadoAnalisis.Bridges','TratadoAnalisis.Chapter7_0010')),'Forbidden import: '+n);seen.add(n)
  pending.extend(x for x in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(\S+)',(ROOT/(n.replace('.','/')+'.lean')).read_text(encoding='utf-8-sig')) if x.startswith('TratadoAnalisis'))
 need(len(seen)==52 and seen==set((C/'IMPORTS-LOCALES.txt').read_text().splitlines()),'Import closure mismatch');print('PASS: 185/185 sources; 159/159 historical; 52 independent modules',flush=True)
 for label,root in [('C09','TratadoAnalisis.Cauchy.BisectionCompletion'),('C10','TratadoAnalisis.Cauchy.Density')]:
  pending=[root];current=set()
  while pending:
   n=pending.pop()
   if n in current:continue
   need(n!='TratadoAnalisis' and not n.startswith(('TratadoAnalisis.Dedekind','TratadoAnalisis.Abstract','TratadoAnalisis.Bridges','TratadoAnalisis.Chapter7_0010')),'Forbidden '+label+' import: '+n);current.add(n)
   pending.extend(x for x in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(\S+)',(ROOT/(n.replace('.','/')+'.lean')).read_text(encoding='utf-8-sig')) if x.startswith('TratadoAnalisis'))
  print(f'PASS {label} independent local import closure: {len(current)} modules',flush=True)

 for n in tracked:
  if n.startswith('TratadoAnalisis/') and n.endswith('.lean'):
   imports=re.findall(r'(?m)^\s*(?:public\s+)?import\s+(\S+)',(ROOT/n).read_text(encoding='utf-8-sig'))
   if n.startswith('TratadoAnalisis/Chapter24/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter24') for x in imports),'Retroactive Chapter 24 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter23/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter23') for x in imports),'Retroactive Chapter 23 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter22/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter22') for x in imports),'Retroactive Chapter 22 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter21/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter21') for x in imports),'Retroactive Chapter 21 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter20/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter20') for x in imports),'Retroactive Chapter 20 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter19/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter19') for x in imports),'Retroactive Chapter 19 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter18/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter18') for x in imports),'Retroactive Chapter 18 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter17/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter17') for x in imports),'Retroactive Chapter 17 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter16/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter16') for x in imports),'Retroactive Chapter 16 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter15/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter15') for x in imports),'Retroactive Chapter 15 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter14/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter14') for x in imports),'Retroactive Chapter 14 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter13/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter13') for x in imports),'Retroactive Chapter 13 import: '+n)
   if n.startswith('TratadoAnalisis/Chapter12/'):continue
   need(not any(x.startswith('TratadoAnalisis.Chapter12') for x in imports),'Retroactive Chapter 12 import: '+n)
   if not n.startswith('TratadoAnalisis/Comparison/'):
    need(not any(x.startswith('TratadoAnalisis.Comparison') for x in imports),'Retroactive Chapter 11 import: '+n)

def audit(logdir):
 merged={}
 for k,probe,ref,n in GROUPS:
  b=baseline(ROOT/ref);g=logs(logdir/(k+'.log'));need(len(b)==n and g==b and not set(g)&set(merged),'Audit mismatch: '+k);merged.update(g);print(f'PASS {k}: {n} exact fingerprints',flush=True)
 current=logs(logdir/'C09.log');need(len(current)>=70 and all(set(a)<= {'propext','Quot.sound'} for a in current.values()),'New C09 axiom audit mismatch');print(f'PASS C09: {len(current)} declarations, including generated/private helpers; zero Choice/sorryAx',flush=True)
 completion=logs(logdir/'C10.log');need(len(completion)>=7 and all(set(a)<= {'propext','Quot.sound'} for a in completion.values()),'New C10 axiom audit mismatch');print(f'PASS C10: {len(completion)} declarations, including generated/private helpers; zero Choice/sorryAx/own axioms',flush=True)
 quotient_partition=logs(logdir/'QuotientPartitionAudit-strict.log')
 decls={'TratadoAnalisis.Foundations.BinaryQuotient.'+n for n in (
  'classOf','classOf_eq_iff','quotientSet','mem_quotientSet_iff')}
 decls.update('TratadoAnalisis.Foundations.QuotientPartition.'+n for n in (
  'TA_DEF_00015_mem_classOf_iff','TA_PRO_00008_classOf_subset_and_self',
  'TA_PRO_00009_classOf_eq_of_common_member','TA_PRO_00009_classOf_inter_empty_of_ne',
  'TA_PRO_00009_classOf_eq_or_inter_empty','IsPartition',
  'TA_PRO_00010_quotientSet_subset','TA_THM_00003_quotientSet_isPartition'))
 need(set(quotient_partition)==decls and all(set(a)<= {'propext','Quot.sound'} for a in quotient_partition.values()),'TA-THM-00003 axiom audit mismatch')
 print('PASS TA-THM-00003: equivalence classes form a partition; zero Choice/sorryAx/own axioms',flush=True)
 rule=logs(logdir/'UniqueRuleFunctionAudit-strict.log')
 decl='TratadoAnalisis.Foundations.RelationalFunctions.TA_PRO_00427_unique_rule_function'
 need(set(rule)=={decl} and set(rule[decl])<= {'propext','Quot.sound'},'TA-PRO-00427 axiom audit mismatch')
 print('PASS TA-PRO-00427: complete statement; zero Choice/sorryAx/own axioms',flush=True)
 elementary=logs(logdir/'ElementarySetsAudit-strict.log')
 decls={'TratadoAnalisis.Chapter0.ElementarySets.'+n for n in (
  'TA_PRO_00001_subset_refl','TA_PRO_00002_subset_trans','TA_THM_00001_subset_antisymm',
  'empty_exists_unique_from','TA_PRO_00003_empty_exists_unique','TA_PRO_00004_empty_subset',
  'binary_membership_laws','mem_powerset_iff','DisjointSets','singleton_eq_iff',
  'unordered_pair_eq_iff','ordered_pair_formula','ordered_pair_eq_iff','cartesian_product_exists_unique')}
 need(set(elementary)==decls and all(set(a)<= {'propext','Quot.sound'} for a in elementary.values()),f'§§0.2–3 axiom audit mismatch: {elementary}')
 print('PASS §§0.2–3: elementary sets and Cartesian product in ZFSet; zero Choice/sorryAx/own axioms',flush=True)
 relation_bridges=logs(logdir/'RelationManuscriptBridgesAudit-strict.log')
 decls={'TratadoAnalisis.Chapter0.RelationManuscriptBridges.'+n for n in (
  'cartesianProductFoundational_eq_prod','quotientSet_exists_unique_by_formula')}
 need(set(relation_bridges)==decls and all(set(a)<= {'propext','Quot.sound'} for a in relation_bridges.values()),f'§§0.4–5 relation bridge axiom audit mismatch: {relation_bridges}')
 print('PASS §§0.4–5: exact Cartesian product bridge and canonical quotient existence; zero Choice/sorryAx/own axioms',flush=True)
 function_bridges=logs(logdir/'FunctionManuscriptBridgesAudit-strict.log')
 decls={'TratadoAnalisis.Chapter0.FunctionManuscriptBridges.'+n for n in (
  'functionTriple_iff_graph_subset_and_unique','graph_eq_of_typed_pairs',
  'composeTriple_eq_relationCompose_triple','inverseTriple_eq_relationInverse_triple')}
 need(set(function_bridges)==decls and all(set(a)<= {'propext','Quot.sound'} for a in function_bridges.values()),f'§0.6 graph bridge axiom audit mismatch: {function_bridges}')
 print('PASS §0.6: exact graph typing, composition and inversion; zero Choice/sorryAx/own axioms',flush=True)
 orders=logs(logdir/'SetOrdersAudit-strict.log')
 decls={'TratadoAnalisis.Chapter0.SetOrders.'+n for n in (
  'IsPreorder','IsPartialOrder','IsTotalOrder','Strict',
  'strictOrderGraph','relates_strictOrderGraph_iff','strict_irrefl','strict_trans',
  'strict_trichotomy','IsUpperBound','IsLowerBound','IsBoundedAbove',
  'IsBoundedBelow','IsMaximum','IsMinimum','maximum_unique',
  'minimum_unique','IsSupremum','IsInfimum','supremum_unique',
  'infimum_unique','supremum_exists_unique_of_exists','infimum_exists_unique_of_exists')}
 need(set(orders)==decls and all(set(a)<= {'propext','Quot.sound'} for a in orders.values()),f'§0.7 axiom audit mismatch: {orders}')
 print('PASS §0.7: orders, bounds and uniqueness of extrema in ZFSet; zero Choice/sorryAx/own axioms',flush=True)
 relations=logs(logdir/'SetRelationsAudit-strict.log')
 decls={'TratadoAnalisis.Foundations.SetRelations.'+n for n in (
  'IsRelation','Relates','relates_mem','relationDomain','relationRange','mem_relationDomain_iff',
  'mem_relationRange_iff','relationInverse','relates_relationInverse_iff','relationCompose',
  'relates_relationCompose_iff','TA_PRO_00007_inverse_and_compose_typed','RelReflexive','RelSymmetric',
  'RelAntisymmetric','RelTransitive','RelTotal','IsEquivalenceRelation',
  'isEquivalenceRelation_iff_equivalenceOn','composeTriple_value_iff_relates','inverseTriple_value_iff_relates')}
 need(set(relations)==decls and all(set(a)<= {'propext','Quot.sound'} for a in relations.values()),'TA-DEF-00014 axiom audit mismatch')
 print('PASS TA-DEF-00009–00014 and TA-PRO-00007: relations on ZFSet; zero Choice/sorryAx/own axioms',flush=True)
 indexed=logs(logdir/'IndexedRecursionAudit-strict.log')
 decls={'TratadoAnalisis.Naturals.Recursion.'+n for n in ('IsIndexedRecursive','TA_COR_00139_indexed_recursion')}
 need(set(indexed)==decls and all(set(a)<= {'propext','Quot.sound'} for a in indexed.values()),'TA-COR-00139 axiom audit mismatch')
 print('PASS TA-COR-00139: complete statement; zero Choice/sorryAx/own axioms',flush=True)
 chapter01=logs(logdir/'Chapter01Audit-strict.log')
 decls={f'TratadoAnalisis.Naturals.{module}.{name}' for module,names in {
  'Chapter01Foundations': (
   'omegaTA_set_induction','restrictGraphFoundational_eq_inter','restrictGraphFoundational_exists_unique',
  ),
  'Chapter01Arithmetic': (
   'natAdd_zero_left','natAdd_succ_left','natAdd_assoc',
   'natAdd_comm','natAdd_cancel_right','natAdd_zero_iff',
   'natMul_zero_left','natMul_succ_left','natMul_one_left',
   'natMul_one_right','natAdd_mul','natMul_zero_iff',
  ),
  'Chapter01Order': (
   'natLETA_iff_subset','natStrict_iff_proper_subset','mem_add_succ',
   'natStrongInduction',
  ),
  'Chapter01OrderedLaws': (
   'natAdd_le_add_right','natAdd_lt_add_right','natMul_le_mul_right',
   'natMul_lt_mul_right','nat_well_order_of_decidable_membership',
   'firstNatCode','firstNatCode_spec','exists_boundedNatCodeTest',
   'firstNatCode_minimum',
  ),
 }.items() for name in names}
 need(set(chapter01)==decls and chapter01['TratadoAnalisis.Naturals.Chapter01OrderedLaws.firstNatCode']==()
  and all(set(a)<= {'propext','Quot.sound'} for a in chapter01.values()),f'Chapter 1 axiom audit mismatch: {chapter01}')
 print('PASS Chapter 1: foundational graphs, arithmetic, order and bounded minimum search; zero Choice/sorryAx/own axioms',flush=True)
 chapter02=logs(logdir/'Chapter02Audit-strict.log')
 decls={f'TratadoAnalisis.Integers.{module}.{name}' for module,names in {
  'Chapter02Arithmetic': (
   'intNeg_class_swap','intNegTriple_exists_unique','IntSub',
   'intSubGraph','mem_intSubGraph_iff','intSubGraph_isFunc',
   'intSub_iff_add','intAdd_equation_solution','intAdd_equation_exists_unique',
  ),
  'Chapter02Embedding': (
   'intEmbedTriple','intEmbedTriple_isFunction','intEmbedTriple_value_iff_graph',
   'intEmbedTriple_value_iff','intEmbedTriple_injective','intEmbedTriple_zero',
   'intEmbedTriple_one','intEmbedTriple_add','intEmbedTriple_mul',
   'intEmbedTriple_le_iff',
  ),
  'Chapter02Representatives': (
   'intRel_pair_iff','intClass_eq_iff_cross_add','IntPositiveWitness',
   'IntNegativeWitness','int_sign_normal_form_graph','intLE_class_iff_cross_add',
  ),
 }.items() for name in names}
 need(set(chapter02)==decls and all(set(a)<= {'propext','Quot.sound'} for a in chapter02.values()),f'Chapter 2 axiom audit mismatch: {chapter02}')
 print('PASS Chapter 2: integer subtraction and additive equations, graph embedding, signed normal form and order on representatives; zero Choice/sorryAx/own axioms',flush=True)
 chapter03=logs(logdir/'Chapter03Audit-strict.log')
 decls={f'TratadoAnalisis.Rationals.{module}.{name}' for module,names in {
  'Chapter03Embedding': (
   'ratEmbedTriple','ratEmbedTriple_isFunction','ratEmbedTriple_value_iff_graph',
   'ratEmbedTriple_value_iff','ratEmbedTriple_injective','ratEmbedTriple_zero',
   'ratEmbedTriple_one','ratEmbedTriple_add','ratEmbedTriple_mul',
   'ratEmbedTriple_neg','ratEmbedTriple_le_iff','natRatEmbed_value_iff_graph',
   'natRatEmbed_value_iff','natRatEmbed_eq_compose','natRatEmbed_injective',
   'natRatEmbed_zero','natRatEmbed_one','natRatEmbed_add',
   'natRatEmbed_mul','natRatEmbed_le_iff','RationalArchimedean',
   'rational_archimedean',
  ),
  'Chapter03Operations': (
   'ratAdd_triple_exists_unique','ratNeg_triple_exists_unique','ratMul_triple_exists_unique',
   'ratInv_triple_exists_unique','ratDiv_embedded_ints','rat_positive_denominator',
  ),
  'Chapter03Parity': (
   'evenOmegaTA_iff_graph','oddOmegaTA_iff_graph','omegaTA_parity_dichotomy',
   'omegaTA_even_square_implies_even','natTwoTA_eq_succ_one','natTwoTA_add_one_one',
  ),
 }.items() for name in names}
 need(set(chapter03)==decls and all(set(a)<= {'propext','Quot.sound'} for a in chapter03.values()),f'Chapter 3 axiom audit mismatch: {chapter03}')
 print(f'PASS Chapter 3: {len(chapter03)} declarations on rational embeddings, operations and natural parity; zero Choice/sorryAx/own axioms',flush=True)
 chapter04=logs(logdir/'Chapter04Audit-strict.log')
 decls={f'TratadoAnalisis.AbstractCompleteness.{module}.{name}' for module,names in {
  'Chapter04Archimedean': (
   'archimedean_iff_numeral_image_unbounded', 'HasSmallNumeralReciprocals',
   'archimedean_iff_small_numeral_reciprocals', 'rational_canonical_numeral_graph',
   'rational_canonical_numeral_triple', 'rational_archimedean_iff_chapter03',
   'rational_archimedean_editorial', 'archimedean_subfield_dense',
  ),
  'Chapter04Completion': (
   'IsOrderedFieldEmbeddingTriple', 'orderedFieldEmbeddingTriple_of_existing',
   'IsRationalOrderedCompletion', 'orderedFieldEmbedding_image_isSubfield',
   'rationalOrderedCompletion_image_dense', 'rationalOrderedCompletion_between',
  ),
  'Chapter04Field': (
   'field_mul_zero_bilateral', 'field_mul_opposite_left', 'field_mul_opposites_eq',
   'field_mul_left_cancel_nonzero', 'field_mul_eq_zero_or', 'difference_nonnegative_iff',
   'opposite_reverses_le_iff', 'square_nonnegative', 'add_right_strict_iff',
   'mul_right_strict_iff_of_positive', 'canonicalNumeralTriple',
   'canonicalNumeralTriple_value_iff_graph', 'canonicalNumeralTriple_exists_unique',
   'orderedField_dense', 'subfield_isField',
  ),
  'Chapter04Intervals': (
   'closedInterval', 'openInterval', 'leftClosedInterval', 'rightClosedInterval',
   'mem_closedInterval_iff', 'mem_openInterval_iff', 'mem_leftClosedInterval_iff',
   'mem_rightClosedInterval_iff', 'closedInterval_inhabited_iff', 'openInterval_inhabited_iff',
   'closedInterval_ne_empty_iff', 'openInterval_ne_empty_iff', 'mem_centeredInterval_iff_absolute',
   'mem_closedIntervalIntersection_iff_intervals',
  ),
 }.items() for name in names}
 need(set(chapter04)==decls and all(set(a)<= {'propext','Quot.sound'} for a in chapter04.values()),f'Chapter 4 axiom audit mismatch: {chapter04}')
 print(f'PASS Chapter 4: {len(chapter04)} declarations on ordered fields, intervals, Archimedean fields and rational completions; zero Choice/sorryAx/own axioms',flush=True)
 chapter05=logs(logdir/'Chapter05Audit-strict.log')
 decls={f'TratadoAnalisis.Dedekind.{module}.{name}' for module,names in {
  'Chapter05AlphaTwo': (
   'mem_alphaTwoCut_iff_square', 'squareFractionCodes', 'squareFractionCodes_value',
   'alphaTwoMemCodes', 'alphaTwoMemCodes_spec', 'alphaTwoMemCodes_congr',
   'alphaTwoMemCodes_respects_ratRel', 'alphaTwoCut_rationalSection_distinguishing_member',
  ),
  'Chapter05Embedding': (
   'dedekindEmbedding_value_iff', 'dedekindEmbedding_injective', 'dedekindEmbedding_le_iff',
   'dedekindEmbedding_lt_iff', 'dedekindEmbeddingImage', 'mem_dedekindEmbedding_image_iff',
   'alphaTwo_outside_dedekindEmbedding_image', 'dedekindEmbedding_not_surjective',
   'dedekindEmbedding_image_proper_subset',
  ),
  'Chapter05RationalSection': (
   'compareRatCodes_lt_iff_mem_section', 'rational_ne_rationalSection',
  ),
 }.items() for name in names}
 need(set(chapter05)==decls and all(set(a)<= {'propext','Quot.sound'} for a in chapter05.values()),f'Chapter 5 axiom audit mismatch: {chapter05}')
 print(f'PASS Chapter 5: {len(chapter05)} declarations on Dedekind cuts, executable alpha-two membership and the rational embedding; zero Choice/sorryAx/own axioms',flush=True)
 chapter06=logs(logdir/'Chapter06Audit-strict.log')
 decls={f'TratadoAnalisis.Dedekind.{module}.{name}' for module,names in {
  'Chapter06Additive': (
   'dedAdd_value_iff', 'dedNeg_value_iff', 'dedSub_value_iff', 'dedekindEmbedding_add_value_iff',
   'dedekindEmbedding_zero_value', 'dedekindEmbedding_neg_value_iff',
   'dedekindEmbedding_sub_value_iff',
  ),
  'Chapter06Embedding': (
   'dedekindEmbedding_orderedFieldTriple', 'dedekindEmbedding_preserves_inv',
   'dedekindEmbedding_preserves_div',
  ),
  'Chapter06Multiplicative': (
   'positivePart_ne_empty', 'positiveMul_value_iff', 'dedMul_value_iff', 'positiveInv_value_iff',
   'dedInv_value_iff', 'dedDiv_value_iff',
  ),
 }.items() for name in names}
 need(set(chapter06)==decls and all(set(a)<= {'propext','Quot.sound'} for a in chapter06.values()),f'Chapter 6 axiom audit mismatch: {chapter06}')
 print(f'PASS Chapter 6: {len(chapter06)} declarations on Dedekind arithmetic and the canonical ordered-field embedding; zero Choice/sorryAx/own axioms',flush=True)
 chapter07=logs(logdir/'Chapter07Audit-strict.log')
 decls={f'TratadoAnalisis.Dedekind.{module}.{name}' for module,names in {
  'Chapter07Completion': (
   'dedekind_rational_ordered_completion', 'dedekind_embedding_image_dense',
   'dedekind_embedding_between',
  ),
  'Chapter07CutPosition': (
   'dedekindEmbedding_lt_of_cut_mem', 'cut_mem_iff_dedekindEmbedding_lt',
  ),
  'Chapter07Supremum': (
   'dedSupDomain', 'mem_dedSupDomain_iff', 'mem_dedSupDomain_iff_inhabited', 'dedSupUnion_mem_cuts',
   'dedSupUnion_isSupremum', 'dedSupGraph', 'dedSupFunction', 'dedSupFunction_isTriple',
   'dedSupFunction_value_iff_union', 'dedSupFunction_value_iff_supremum',
   'dedSupFunction_value_of_inhabited',
  ),
 }.items() for name in names}
 need(set(chapter07)==decls and all(set(a)<= {'propext','Quot.sound'} for a in chapter07.values()),f'Chapter 7 axiom audit mismatch: {chapter07}')
 print(f'PASS Chapter 7: {len(chapter07)} declarations on the Dedekind supremum triple, rational completion and cut position; zero Choice/sorryAx/own axioms',flush=True)
 chapter08=logs(logdir/'Chapter08Audit-strict.log')
 decls={f'TratadoAnalisis.Cauchy.{module}.{name}' for module,names in {
  'Chapter08Bisection': (
   'fractionPairValue', 'bisectStepCodes', 'bisectStepCodes_spec', 'bisectStepCodes_value',
   'bisectStepCodes_congr', 'bisectIterateCodes', 'bisectIterateCodes_congr', 'bisectStatesCodes',
   'bisectStatesCodes_spec', 'bisectStatesCodes_iff', 'bisectStatesCodes_sequenceValues',
  ),
  'Chapter08EffectiveModuli': (
   'EvaluatesModulus', 'inducedCauchyModulusCodes', 'inducedCauchyModulusCodes_spec',
   'EvaluatesSequence', 'cauchyBoundCodes', 'cauchyBoundCodes_spec',
  ),
  'Chapter08FractionCodes': (
   'fractionOfNat', 'dyadicFraction', 'addFractionCodes', 'mulFractionCodes', 'negFractionCodes',
   'halfFractionCodes', 'midpointFractionCodes', 'ratClassOfCodes_fractionOfNat',
   'ratClassOfCodes_zero', 'ratClassOfCodes_one', 'ratClassOfCodes_two', 'addFractionCodes_spec',
   'mulFractionCodes_spec', 'negFractionCodes_spec', 'dyadicFraction_spec',
   'halfFractionCodes_spec', 'midpointFractionCodes_spec',
  ),
  'Chapter08Width': (
   'firstWidthIndex', 'firstWidthIndex_compare', 'firstWidthIndex_congr', 'dyadicFraction_eq_width',
   'nat_mul_bisectWidth_le_one', 'compare_dyadic_iff_width_lt', 'firstWidthIndex_minimal',
   'firstWidthIndex_widths_small', 'firstWidthIndex_cauchy_tail', 'bisectionCauchyModulus',
   'bisectionCauchyModulus_value', 'bisectionCauchyModulus_isModulus',
  ),
 }.items() for name in names}
 need(set(chapter08)==decls and all(set(a)<= {'propext','Quot.sound'} for a in chapter08.values()),f'Chapter 8 axiom audit mismatch: {chapter08}')
 print(f'PASS Chapter 8: {len(chapter08)} declarations on executable rational bisection, first width index and effective moduli; zero Choice/sorryAx/own axioms',flush=True)
 chapter09_log=logdir/'Chapter09Audit-strict.log'
 chapter09=logs(chapter09_log)
 decls={'TratadoAnalisis.Cauchy.'+module+'.'+name for module,names in {
  'Chapter09Field': (
   'CauchyAdd', 'CauchyMul', 'CauchyLE', 'binaryLaws', 'cauchyDistributive', 'cauchyField',
   'cauchyTotalOrder', 'cauchyOrderedField', 'rationalEmbeddingFunction',
   'rationalEmbeddingFunction_value_iff', 'rationalEmbeddingFunction_injective',
   'rationalEmbeddingFunction_add', 'rationalEmbeddingFunction_mul', 'rationalEmbeddingFunction_neg',
   'rationalEmbeddingFunction_sub', 'rationalEmbeddingFunction_inv',
   'rationalEmbeddingFunction_le_iff', 'rationalEmbeddingFunction_lt_iff',
   'rationalEmbeddingFunction_orderedFieldTriple',
  ),
  'Chapter09Inverse': (
   'safeReciprocal_of_not_converges', 'InverseRelation', 'inverseRelation_iff',
   'inverseRelation_exists_unique', 'inverseFunction', 'inverseFunction_isFunction',
   'inverseFunction_exists_unique', 'inverseFunction_value_iff', 'inverseFunction_value',
  ),
  'Chapter09NullSequences': (
   'nullSequences', 'mem_nullSequences_iff', 'mem_nullSequences_iff_abs', 'nullSequences_subset',
   'constant_zero_mem_nullSequences', 'seqAdd_mem_nullSequences', 'seqNeg_mem_nullSequences',
   'seqSub_mem_nullSequences', 'seqMul_mem_nullSequences_of_bounded',
   'seqMul_mem_nullSequences_of_cauchy', 'cauchyEquivalent_iff_sub_mem_nullSequences',
   'cauchyEquivalenceRelation', 'relates_cauchyEquivalenceRelation_iff',
   'cauchyEquivalenceRelation_isEquivalenceRelation', 'cauchyClass_eq_classOf',
   'cauchyQuotientTA_eq_quotientSet', 'ofSequence_eq_iff_sub_mem_nullSequences',
   'ofSequence_eq_zero_iff_mem_nullSequences', 'ofSequence_ne_zero_iff_not_mem_nullSequences',
  ),
  'Chapter09Order': (
   'asymptoticComparison', 'asymptoticComparison_isRelation', 'asymptoticComparison_iff',
   'eventualNegativeMargin_iff', 'eventual_sign_of_not_null', 'cauchyOrder',
   'cauchyOrder_isRelation', 'cauchyOrder_iff', 'eventualStrictMargin_iff_positive_difference',
   'ofSequence_lt_of_positive_difference', 'ofSequence_lt_iff_positive_difference',
  ),
  'Chapter09Quotient': (
   'classFunction', 'classFunction_isFunction', 'classFunction_value_iff', 'cauchyProjection',
   'cauchyProjection_value_iff', 'cauchyProjection_surjective', 'classPairs', 'binaryClassFunction',
   'binaryClassFunction_isFunction', 'binaryClassFunction_value_iff',
   'binaryClassFunction_existsUnique', 'cauchyAddFunction', 'cauchyAddFunction_isFunction',
   'cauchyAddFunction_value_iff', 'cauchyAddFunction_existsUnique', 'cauchyMulFunction',
   'cauchyMulFunction_isFunction', 'cauchyMulFunction_value_iff', 'cauchyMulFunction_existsUnique',
   'cauchyNegFunction', 'cauchyNegFunction_isFunction', 'cauchyNegFunction_value_iff',
   'cauchyNegFunction_existsUnique', 'cauchySubFunction', 'cauchySubFunction_isFunction',
   'cauchySubFunction_value_iff', 'cauchySubFunction_existsUnique',
  ),
  'Chapter09SafeReciprocal': (
   'safeReciprocalFunction', 'safeReciprocalFunction_isFunction', 'safeReciprocalFunction_value_iff',
   'compareRatCodes_zero_iff', 'safeInvCodes', 'safeInvCodes_zero', 'nonzeroIntegerCode',
   'safeInvCodes_nonzero', 'safeInvCodes_spec', 'safeInvCodes_congr', 'safeReciprocalCodes',
   'safeReciprocalCodes_spec',
  ),
  'Chapter09Tails': (
   'ofSequence_eq_of_same_tail', 'bisectWidths_positive_null', 'exists_pointwise_lt_same_class',
  ),
 }.items() for name in names}
 summary=re.search(r'(?m)^PASS Chapter 9 dependencies: (\d+) roots, (\d+) new declarations$',chapter09_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])>int(summary[2])==len(chapter09),'Incomplete Chapter 9 dependency audit')
 need(decls<=set(chapter09) and all(set(a)<= {'propext','Quot.sound'} for a in chapter09.values()),f'Chapter 9 axiom audit mismatch: {chapter09}')
 print(f'PASS Chapter 9: {len(decls)} named declarations, {len(chapter09)} including generated helpers; {summary[1]} dependency roots; zero Choice/sorryAx/own axioms',flush=True)
 chapter10_log=logdir/'Chapter10Audit-strict.log'
 chapter10=logs(chapter10_log)
 decls={'TratadoAnalisis.Cauchy.'+module+'.'+name for module,names in {
  'Chapter10Absolute': (
   'absoluteValue_iff', 'absoluteValueFunction', 'absoluteValueFunction_isFunction',
   'absoluteValueFunction_value_iff',
  ),
  'Chapter10Bisection': (
   'statePair', 'statePair_mem', 'bisectGraph', 'bisectGraph_isFunc', 'bisectFunction',
   'bisectFunction_isFunction', 'bisectFunction_value', 'bisectFunction_branches', 'recursion_value_iff',
   'IsBisectPair', 'bisectPair_existsUnique', 'strict_gap', 'numeral_mul_width_le',
   'width_eventually_positive_lt', 'supremum_unique', 'supremum_of_ne_empty',
  ),
  'Chapter10Completion': (
   'upperBound_iff', 'supremum_iff', 'supremumProperty_iff_positive', 'cauchyCompleteOrderedField',
   'cauchy_rational_ordered_completion',
  ),
  'Chapter10Density': (
   'cauchy_embedding_image_dense', 'cauchy_embedding_between',
  ),
  'Chapter10Diagonal': (
   'diagCFunction', 'diagCFunction_isFunction', 'diagCFunction_value_iff', 'diagCFunction_cauchy',
   'embeddedRationalSequence_eq_compose', 'internalCauchySequences', 'mem_internalCauchySequences_iff',
   'limitFunction', 'limitFunction_isFunction', 'limitFunction_value_iff', 'limitFunction_diagCClass',
  ),
  'Chapter10EffectiveDiagonal': (
   'Approximates', 'OuterModulus', 'outer_cauchy', 'diagonalCodes', 'diagonalSequence',
   'diagonalSequence_mem', 'diagonalCodes_spec', 'diagonal_error', 'diagonal_tail',
   'diagonalModulusCodes', 'diagonalModulus', 'diagonalModulusCodes_spec', 'diagonalModulus_correct',
   'diagonal_same_limit', 'effective_limit',
  ),
  'Chapter10Enumeration': (
   'naturalPairs', 'encodedPair', 'encodedPair_mem', 'pairCodeFunction', 'pairCodeFunction_value_iff',
   'pairCodeFunction_injective', 'pairDecodeFunction', 'pairDecodeFunction_value_iff',
   'pairDecodeFunction_surjective', 'pairDecodeFunction_default', 'integerEnumerationFunction',
   'integerEnumerationFunction_value_iff', 'integerEnumerationFunction_surjective',
   'safeIntegerEnumerationFunction', 'safeIntegerEnumerationFunction_isFunction',
   'safeIntegerEnumerationFunction_value_iff', 'rationalEnumerationSequence_surjectiveTriple',
   'rationalEnumerationCodes', 'rationalEnumerationCodes_spec',
  ),
  'Chapter10Numerals': (
   'numeral_value', 'numeral_embedding', 'archimedean_graph',
  ),
  'Chapter10Selector': (
   'admissibleIndices', 'mem_admissibleIndices_iff', 'IsLeastAdmissible', 'isLeastAdmissible_unique',
   'approximationFunction', 'approximationFunction_isFunction', 'approximationFunction_value_iff',
   'approximationFunction_of_nonpositive', 'approximationFunction_at_minimum',
   'leastAdmissible_exists_unique', 'admissibleIndices_nonempty_iff',
  ),
 }.items() for name in names}
 summary=re.search(r'(?m)^PASS Chapter 10 dependencies: (\d+) roots, (\d+) new declarations$',chapter10_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])>int(summary[2])==len(chapter10),'Incomplete Chapter 10 dependency audit')
 need(decls<=set(chapter10) and all(set(a)<= {'propext','Quot.sound'} for a in chapter10.values()),f'Chapter 10 axiom audit mismatch: {chapter10}')
 print(f'PASS Chapter 10: {len(decls)} public declarations, {len(chapter10)} including private/generated helpers; {summary[1]} dependency roots; zero Choice/sorryAx/own axioms',flush=True)
 chapter11_log=logdir/'Chapter11Audit-strict.log'
 chapter11=logs(chapter11_log)
 decls={'TratadoAnalisis.Comparison.'+n for n in (
  'phi_add', 'phi_zero', 'phi_neg', 'AtBoundary', 'boundaryIndices', 'mem_boundaryIndices_iff',
  'boundaryIndices_inhabited', 'LeastBoundaryIndex', 'leastBoundaryIndex_unique',
  'leastBoundaryIndex_existsUnique', 'BoundarySelection', 'selectorDomain', 'selD',
  'selD_isFunction', 'selD_value_iff', 'selD_nonpositive', 'selD_correct', 'seqD', 'seqD_mem',
  'seqD_value_iff', 'seqD_boundary', 'seqDFunction', 'seqDFunction_isFunction',
  'seqDFunction_value_iff', 'member_lt_seqD_add', 'seqD_mem_cauchySequences', 'seqDRestricted',
  'seqDRestricted_isFunction', 'seqDRestricted_value_iff', 'seqDRestricted_iff_seqDFunction',
  'lower', 'lower_of_bounded', 'lower_mem', 'cauchyProjection_eq_quotientProjection',
  'cauchyEquivalenceOn', 'lowerFunction_respects', 'phiFunction', 'phiFunction_isFunction',
  'phiFunction_ofSequence', 'phiFunction_value_iff', 'phiFunction_factor',
  'phiFunction_existsUnique', 'eq_phiFunction_iff', 'phiFunction_bijective',
  'IsOrderedFieldIsomorphismTriple', 'isomorphism_iff_surjective', 'phiInverse',
  'phiInverse_isTwoSided', 'phiInverse_existsUnique', 'phiInverse_value_iff',
  'phiInverse_eq_compose', 'phiFunction_orderedFieldEmbedding', 'phiFunction_isomorphism',
  'canonical_isomorphism', 'mem_lower_iff_margin', 'mem_lower_iff', 'BelowEventually',
  'margin_necessary', 'lowerFunction', 'lowerFunction_isFunction', 'lowerFunction_value_iff',
  'phi_mul', 'phi_mul_value', 'phi_mono', 'phi_lt_iff', 'phi_proper_subset_iff', 'phi_le_iff',
  'phi_eq_iff', 'phiFunction_domain', 'phiFunction_injective', 'phi_positive_cut',
  'phi_mul_subset_positiveMul', 'positiveMul_subset_phi_mul', 'phi_positiveMul',
  'phi_positiveMul_value', 'phi_rational', 'phi_compose_rationalEmbedding', 'phi_one',
  'cut_subset_lower_seqD', 'lower_seqD_subset_cut', 'lower_seqD_eq', 'phi_seqD',
  'phiFunction_surjective', 'phi', 'phi_subset', 'mem_phi_iff', 'trace_between', 'phi_ofSequence',
  'lower_congr', 'phi_mem')}
 summary=re.search(r'(?m)^PASS Chapter 11 dependencies: (\d+) roots$',chapter11_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter11),'Incomplete Chapter 11 dependency audit')
 need(decls<=set(chapter11) and all(set(a)<= {'propext','Quot.sound'} for a in chapter11.values()),f'Chapter 11 axiom audit mismatch: {chapter11}')
 print(f'PASS Chapter 11: {len(decls)} public declarations, {len(chapter11)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter12_log=logdir/'Chapter12Audit-strict.log'
 chapter12=logs(chapter12_log)
 decls={'TratadoAnalisis.Chapter12.'+n for n in (
  'uniqueOutput', 'output_spec', 'OrderedFieldData', 'El', 'El.ext', 'out', 'plus_spec',
  'times_spec', 'plus_eq', 'times_eq', 'opp_unique', 'plus_assoc', 'plus_comm', 'plus_zero',
  'plus_neg', 'times_assoc', 'times_comm', 'times_one', 'times_zero', 'times_plus',
  'times_cancel', 'inv_unique', 'recip', 'times_recip', 'comparable', 'pos_one', 'translate',
  'translate_lt', 'scale_lt', 'scale', 'plus_cancel', 'neg_eq', 'neg_neg_el', 'minus_plus',
  'minus_zero', 'plus_swap', 'plus_four', 'times_swap', 'times_four', 'minus_le', 'minus_sum',
  'plus_times', 'times_minus', 'times_neg', 'neg_times', 'minus_mul', 'div_cancel', 'readValue',
  'read_spec', 'read_eq', 'value_domain', 'descend', 'descend_value', 'descend_isFunction',
  'descend_unique', 'common_value', 'num', 'num_spec', 'num_zero', 'num_one', 'num_add',
  'num_mul', 'num_le', 'natPair', 'difference', 'theta', 'theta_isFunction', 'theta_value',
  'theta_numerals', 'difference_le', 'integer_congr', 'theta_invariant', 'integerCopy',
  'integer_isFunction',
  'integer_factor', 'theta_respects', 'integer_unique', 'integer', 'integer_spec',
  'integer_code', 'integer_zero', 'integer_one', 'integer_nat', 'integer_add', 'integer_neg',
  'integer_mul', 'integer_le', 'integer_inj', 'integer_injective', 'integer_lt', 'prime',
  'prime_field', 'integer_prime', 'integer_image_subset_prime', 'Fraction', 'Fraction.pair',
  'Fraction.domain', 'Fraction.den', 'denominator_ne', 'fraction', 'fraction_clear', 'psi',
  'psi_isFunction', 'psi_value', 'fraction_congr', 'psi_invariant', 'rationalCopy',
  'rational_isFunction', 'rational_factor', 'psi_respects', 'rational_unique', 'rational',
  'rational_spec', 'rational_pair', 'rational_clear', 'rational_integer', 'rational_zero',
  'rational_one', 'rational_add', 'rational_mul', 'rational_le', 'QF', 'Q', 'Emb', 'Completion',
  'Complete', 'Arch', 'realize_embedding', 'reflect_inj', 'reflect_lt', 'map_recip', 'j',
  'j_value', 'j_zero', 'j_one', 'j_add', 'j_mul', 'j_le', 'j_lt', 'j_neg', 'j_nonzero',
  'j_recip', 'rational_neg', 'rational_nonzero', 'rational_inv', 'rational_embedding',
  'rationalImage', 'rational_subfield', 'fraction_prime', 'rational_image_eq_prime',
  'integer_rational_graph', 'j_integer', 'embedding_eq_canonical', 'unique_rational_embedding',
  'completion_canonical',
  'canonical_completion', 'Dense', 'complete_arch', 'arch_image_dense', 'arch_dense',
  'complete_dense', 'lowerTrace', 'trace_sub', 'mem_trace', 'trace_ext', 'traceFunction',
  'traceFunction_isFunction', 'traceFunction_value', 'rational_below', 'rational_above',
  'trace_cut', 'trace_rational', 'trace_mono', 'not_le_lt', 'trace_le', 'trace_lt', 'trace_inj',
  'arch_trace_cut', 'traceImage', 'mem_traceImage', 'traceImage_upper', 'traceImage_bounds',
  'transport', 'transport_value_iff', 'transport_isFunction', 'move', 'move_value', 'move_sup',
  'move_trace', 'move_le', 'move_lt', 'move_injective', 'move_back', 'transport_compose',
  'transport_two_sided', 'transport_bijective', 'transport_inverse', 'move_rational',
  'transport_rational', 'trace_sum', 'j_pos', 'j_neg_iff', 'trace_product', 'move_add',
  'move_zero', 'move_one', 'move_neg', 'move_sub', 'move_nonneg', 'move_mul_nonneg', 'move_mul',
  'move_ne_zero', 'move_recip', 'transport_embedding', 'IsoOver', 'ordered_map_trace',
  'embedding_strict', 'transport_isomorphism', 'transport_over', 'embedding_eq_transport',
  'isomorphism_iff_transport', 'unique_isomorphism', 'unique_completion_isomorphism',
  'dedekindData', 'cauchyData', 'dedekind_completion', 'cauchy_completion', 'characterization',
  'complete_field_characterization', 'phi_eq_transport')}
 summary=re.search(r'(?m)^PASS Chapter 12 dependencies: (\d+) roots, 11 modules$',chapter12_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter12),'Incomplete Chapter 12 dependency audit')
 need(decls<=set(chapter12) and all(set(a)<= {'propext','Quot.sound'} for a in chapter12.values()),'Chapter 12 axiom audit mismatch')
 print(f'PASS Chapter 12: {len(decls)} public declarations, {len(chapter12)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter13_log=logdir/'Chapter13Audit-strict.log'
 chapter13=logs(chapter13_log)
 decls={'TratadoAnalisis.Chapter13.'+n for n in (
  'RealSeq', 'sequences', 'graph', 'graph_function', 'graph_mem', 'term', 'evaluate',
  'evaluate_graph', 'graph_evaluate', 'graph_injective', 'sequence_eq_iff', 'binaryOp',
  'binary_function', 'binary_value', 'unaryOp', 'unary_function', 'unary_value', 'pointwise',
  'constant', 'constants', 'constants_function', 'constants_value', 'constant_operations',
  'segment', 'mem_segment', 'segment_self', 'segment_mono', 'tail', 'Eventual', 'EventualSet',
  'indices', 'mem_indices', 'eventualSet_iff', 'Eventual.all', 'Eventual.witness',
  'Eventual.mono', 'Eventual.and', 'eventual_indices', 'eventual_univ', 'EventualSet.mono',
  'EventualSet.inter', 'Agree', 'Agree.refl', 'Agree.symm', 'Agree.trans', 'agreement',
  'mem_agreement', 'agreement_equivalence', 'agree_iff_tail', 'zero_plus', 'sub_same', 'opp_plus',
  'sub_chain', 'opp_diff', 'add_le_add_el', 'add_lt_add_el', 'lt_plus', 'sub_lt_iff',
  'sub_le_iff', 'sub_pos_iff', 'sub_nonneg_iff', 'sub_small', 'diff_witness', 'opp_spec',
  'mag_unique', 'mag', 'mag_spec', 'mag_pos', 'mag_of_nonneg', 'mag_neg', 'mag_le', 'sides',
  'mag_lt', 'error_lt', 'mag_add', 'mag_mul', 'reverse_triangle', 'mul_pos_el', 'mul_le_el',
  'recip_pos', 'two_pos', 'halfUnit', 'half', 'halfUnit_pos', 'half_pos', 'twice_half',
  'unit_split', 'half_lt', 'error_add', 'Tends', 'Converges', 'tends_sets', 'tends_between',
  'tends_intervals', 'tends_constant', 'Tends.above', 'Tends.below', 'between_el',
  'Tends.separate', 'Tends.nonzero', 'squeeze', 'squeeze_mag', 'Tends.congr', 'Agree.tends_iff',
  'Agree.converges_iff', 'le_of_no_lt', 'limit_order', 'limit_unique', 'limit_existsUnique',
  'limit_rule', 'limit', 'tends_limit', 'limit_eq_iff', 'limit_congr', 'UpperBounded',
  'LowerBounded', 'Bounded', 'bounded_iff', 'prefix_bound', 'bounded_of_eventual', 'bounded_near',
  'Tends.bounded', 'Tends.add', 'Tends.neg', 'Tends.sub', 'Tends.absolute', 'product_error',
  'Tends.mul', 'Tends.const_mul', 'tailSet', 'mem_tailSet', 'range_eq', 'tailSet_subset',
  'tailSet_nonempty', 'tailSet_mono', 'upper_tail', 'lower_tail', 'upperBounded_iff',
  'lowerBounded_iff', 'sup_rule', 'inf_rule', 'upper', 'lower', 'upper_spec', 'lower_spec',
  'le_upper', 'lower_le', 'upper_le', 'le_lower', 'approach_upper', 'approach_lower', 'Rising',
  'Falling', 'MonotoneSeq', 'constant_monotone', 'Rising.bounded', 'Falling.bounded',
  'rising_limit', 'falling_limit', 'monotone_iff', 'rising_lower', 'falling_upper', 'enclose',
  'bounds_envelopes', 'lower_bounded', 'upper_bounded', 'limInf', 'limSup', 'tends_lower',
  'tends_upper', 'envelope_limits', 'tends_of_extremes', 'IsCauchy', 'Tends.cauchy',
  'IsCauchy.bounded', 'width_zero', 'cauchy_limit', 'cauchy_iff', 'AtIndex', 'Selector',
  'Selector.total', 'Selector.inj', 'Selector.injective', 'Selector.growth', 'Selector.cofinal',
  'selector_of_rule', 'selector_comp_iff', 'Selector.comp', 'extract', 'graph_extract',
  'extract_at', 'Subsequence', 'subsequence_iff', 'tail_subsequence', 'extract_comp',
  'Subsequence.trans', 'Subsequence.refl', 'Subsequence.tends', 'Subsequence.bounded',
  'Subsequence.cauchy', 'tends_iff_subsequences', 'numeral_pos', 'radius', 'radius_pos',
  'reciprocal_lt', 'radius_zero', 'LeastIndex', 'least_unique', 'picks', 'picks_unique',
  'picks_hit', 'least_selector', 'Cluster', 'Visits', 'limitPoints', 'cluster_iff_subsequence',
  'Tends.cluster', 'mem_limitPoints', 'Cluster.visits', 'Agree.extract', 'Agree.cluster_iff',
  'Agree.limitPoints_eq', 'cluster_iff_visits', 'limitPoints_singleton', 'cluster_bounds',
  'limitPoints_bounded', 'Recurrent', 'recurrent_iff', 'Recurrent.ordered', 'midpoint',
  'half_pair', 'midpoint_bounds', 'halves', 'right_recurrent', 'recurrent_half', 'bisect',
  'bisect_left', 'bisect_right', 'bisect_spec', 'boxes', 'leftEnd', 'rightEnd', 'Bisects',
  'bisection_unique', 'boxes_recurrent', 'boxes_step', 'boxes_nested', 'rising_steps',
  'falling_steps', 'halving_zero', 'boxes_width_zero', 'boxes_cross', 'interval_point',
  'interval_error', 'boxes_unique_point', 'boxes_cluster', 'bolzano_bound', 'bolzano_weierstrass',
  'limitPoints_nonempty', 'tail_approximation', 'extreme_order', 'cluster_confined',
  'limInf_cluster', 'limSup_cluster', 'limitPoints_extrema', 'extreme_values',
  'convergence_extremes', 'extremes_congr', 'GraphTends', 'GraphCauchy', 'GraphBounded',
  'term_after', 'graph_tends_iff', 'graph_cauchy_iff', 'graph_bounded_iff', 'cauchy_criterion',
  'bolzano_triple', 'graph_singleton_iff', 'fixed_threshold_iff', 'alternating',
  'alternating_values', 'alternating_between', 'alternating_bounded', 'alternating_tails',
  'alternating_extremes', 'alternating_points', 'spike', 'spike_agree', 'spike_zero',
  'spike_extremes', 'numerals_no_cluster')}
 summary=re.search(r'(?m)^PASS Chapter 13 dependencies: (\d+) roots, 16 modules$',chapter13_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter13),'Incomplete Chapter 13 dependency audit')
 need(decls<=set(chapter13) and all(set(a)<= {'propext','Quot.sound'} for a in chapter13.values()),'Chapter 13 axiom audit mismatch')
 print(f'PASS Chapter 13: {len(decls)} public declarations, {len(chapter13)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter14_log=logdir/'Chapter14Audit-strict.log'
 chapter14=logs(chapter14_log)
 decls={'TratadoAnalisis.Chapter14.'+n for n in (
  'onSequences', 'operator_function', 'operator_value', 'sums', 'sums_zero', 'sums_step',
  'sums_unique', 'block', 'recover', 'sums_injective', 'SumsTo', 'Summable', 'Diverges',
  'convergentSeries', 'mem_convergent', 'total', 'total_iff', 'sums_total', 'stable',
  'finite_sum', 'block_same', 'block_step', 'block_join', 'block_split', 'SmallBlocks',
  'small_blocks', 'series_cauchy', 'terms_zero', 'divergence', 'nonzero_limit', 'one_times',
  'zero_times', 'inv_times', 'product_nn', 'mul_left', 'product_le', 'add_bound', 'num_nn',
  'mag_zero', 'mag_one', 'mag_strict', 'reindex', 'next_limit', 'sums_add', 'sums_scale',
  'sums_le', 'blocks_le', 'block_const', 'block_lower', 'block_upper', 'radius_cancel',
  'radius_falling', 'radius_double', 'harmonicBlock', 'harmonic_bounds', 'harmonic_diverges',
  'powers', 'power_zero', 'power_step', 'powers_unique', 'power_add', 'power_mul', 'power_one',
  'power_nn', 'power_pos', 'power_le', 'power_mag', 'geometric_identity', 'split_lt',
  'powers_zero', 'gap_ne', 'geometric_sum', 'powers_large', 'large_diverges', 'geometric_iff',
  'Nonneg', 'rising_sums', 'sums_nn', 'block_nn', 'scale_sums', 'scale_series', 'scale_iff',
  'add_series', 'nonneg_sum', 'nonneg_iff', 'compare_eventual', 'direct_comparison',
  'compare_divergence', 'quotient_rule', 'quo', 'quotient', 'quo_zero', 'quo_value',
  'quo_cancel', 'quotient_bounds', 'limit_comparison', 'zero_comparison', 'dyad', 'dyad_step',
  'dyad_unique', 'dyad_growth', 'dyad_strict', 'dyad_num', 'condensed', 'chunks',
  'condensed_nn', 'half_dyad', 'chunk_bounds', 'telescope', 'shifted_sums', 'chunks_sum',
  'condensation_bounds', 'condensation', 'harmonic_condensation', 'sparse', 'sparse_nn',
  'sparse_example', 'magnitudes', 'Absolute', 'Conditional', 'magnitudes_nn', 'magnitudes_eq',
  'finite_triangle', 'block_triangle', 'absolute_summable', 'absolute_bound', 'domination',
  'absolute_divergence', 'absolute_add', 'absolute_scale', 'interlace', 'pair_sum', 'paired',
  'paired_even', 'paired_odd', 'paired_sums', 'paired_conditional', 'power_strict',
  'power_reflect', 'power_variation', 'power_limit', 'power_above_one', 'power_zero_base',
  'pos_part_sup', 'small_step', 'root_exists', 'root_rule', 'root', 'root_spec', 'root_pos',
  'root_mono', 'root_scale', 'roots', 'roots_nn', 'roots_pow', 'powerPair', 'powerMap',
  'power_function', 'power_value', 'nonnegativeSet', 'rootDomain', 'RootInput', 'rootPair',
  'rootPair_mem', 'rootPair_cover', 'rootPair_injective', 'rootMap', 'root_function',
  'root_value', 'root_power', 'roots_function', 'constantRoots', 'const_pow', 'const_nn',
  'compare_limit', 'positive_indices', 'const_root_limit', 'scaled_root_limit', 'upper_roots',
  'lower_roots', 'root_upper_test', 'roots_of_null', 'root_lower_test', 'TestResult',
  'root_test', 'limsup_test', 'ratios', 'EventuallyNonzero', 'ratio_step', 'ratios_nn',
  'geometric_factor', 'ratio_upper', 'ratio_lower', 'ratio_upper_test', 'ratio_lower_test',
  'ratio_root_limit', 'ratio_test', 'telescopic', 'telescopic_pos', 'harmonic_step',
  'telescopic_eq', 'harmonic_first', 'telescopic_sums', 'telescopic_sum', 'ratios_unique',
  'quotient_one', 'zero_comparison_examples', 'harmonic_ratio', 'harmonic_ratio_limit',
  'telescopic_ratio', 'telescopic_ratio_limit', 'AtBoundary', 'at_boundary',
  'boundary_examples', 'reorder', 'Hits', 'mask', 'mask_hit', 'mask_miss', 'mask_bound',
  'singleTerm', 'single_sum', 'DistinctThrough', 'mask_step', 'finite_identity',
  'finite_abs_bound', 'capture', 'image_bound', 'Matches', 'sums_match', 'mask_prefix',
  'tail_estimate', 'Captures', 'perm_captures', 'captured_tail', 'captured_sum',
  'captured_absolute', 'both_sums', 'rearrangement', 'finite_support', 'permute',
  'permute_graph', 'permute_at', 'indexMap', 'index_function', 'index_value', 'index_bijective',
  'permute_index', 'finite_values', 'finite_preimages', 'triple_captures',
  'triple_rearrangement', 'shuffle', 'shuffle_values', 'shuffle_bijective', 'shuffled',
  'shuffled_terms', 'harmonic_increment', 'shuffled_blocks', 'radius_pair', 'harmonic_rising',
  'interlace_three', 'previous_sum', 'shuffled_limit', 'changed_sum', 'alternate', 'sign_even',
  'sign_odd', 'alternate_even', 'alternate_odd', 'alternate_mag', 'evenSums', 'oddSums',
  'odd_eq', 'even_eq', 'even_gap', 'even_falling', 'odd_rising', 'parity_bounds', 'odd_le_even',
  'parity_limits', 'parity_limit_order', 'leibniz', 'leibniz_iff', 'enclose_sum',
  'consecutive_bounds', 'leibniz_remainder', 'alternating_harmonic', 'gaps', 'gaps_even',
  'gaps_odd', 'gaps_diverge', 'gaps_example', 'partial_sums_function', 'partial_sums_value',
  'sumMap', 'absoluteSeries', 'conditionalSeries', 'mem_absolute', 'mem_conditional',
  'sum_value', 'sum_function', 'absolute_proper', 'graph_series_cauchy', 'sum_supremum',
  'absolute_rearrangement')}
 summary=re.search(r'(?m)^PASS Chapter 14 dependencies: (\d+) roots, 20 modules$',chapter14_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter14),'Incomplete Chapter 14 dependency audit')
 need(decls<=set(chapter14) and all(set(a)<= {'propext','Quot.sound'} for a in chapter14.values()),'Chapter 14 axiom audit mismatch')
 print(f'PASS Chapter 14: {len(decls)} public declarations, {len(chapter14)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter15_log=logdir/'Chapter15Audit-strict.log'
 chapter15=logs(chapter15_log)
 decls={'TratadoAnalisis.Chapter15.'+n for n in (
  'Rad', 'unitRad', 'ball', 'segment', 'closedSegment', 'leftHalf', 'rightHalf', 'mem_ball',
  'ball_segment', 'center', 'smaller_ball', 'dist_pos', 'dist_symm', 'subball', 'Neighbor',
  'ball_neighbor', 'neighbor_mem', 'neighbor_mono', 'neighbor_inter', 'ball_left', 'ball_right',
  'encode', 'decode', 'encoded_sub', 'encoded_part', 'mem_encode', 'decode_encode',
  'encode_decode', 'encode_injective', 'onParts', 'parts_function', 'parts_value',
  'parts_apply', 'family', 'mem_family', 'unionOf', 'interOf', 'interior', 'OpenSet',
  'interior_iff', 'interior_sub', 'interior_mono', 'open_ball', 'open_iff', 'open_empty',
  'open_all', 'open_unionOf', 'open_union', 'open_inter', 'finiteInter', 'open_finiteInter',
  'open_interior', 'greatest_open', 'below', 'above', 'open_below', 'open_above',
  'open_segment', 'not_open_single', 'interior_single', 'empty_by', 'disjoint_iff', 'exterior',
  'exterior_iff', 'exterior_interior', 'open_exterior', 'exterior_sub', 'exterior_disjoint',
  'exterior_separated', 'exterior_anti', 'ClosedSet', 'closed_iff_exterior',
  'closed_iff_disjoint', 'closed_empty', 'closed_all', 'closed_union', 'finiteUnion',
  'closed_finiteUnion', 'recover_prop', 'twice_compl', 'closed_compl', 'closed_interOf',
  'closed_inter', 'closed_segment', 'closed_single', 'all_balls', 'union_outside',
  'finiteness_needed', 'partAt', 'part_value', 'part_eq', 'readFamily', 'indexed_union',
  'indexed_inter', 'indexed_open', 'indexed_closed', 'family_union', 'ProperSub', 'Adherent',
  'closure', 'sub_closure', 'closure_mono', 'closure_inter', 'closure_unionOf',
  'closure_interOf', 'closure_not_exterior', 'closure_iff', 'closure_compl_exterior',
  'compl_closure', 'closed_closure', 'least_closed', 'closed_hull', 'closed_iff',
  'closure_twice', 'closure_empty', 'closure_all', 'closure_single', 'closure_union',
  'strict_closure_inter', 'strict_closure_unionOf', 'derived', 'acc_iff', 'acc_distance',
  'derived_sub', 'derived_mono', 'derived_unionOf', 'Isolated', 'open_acc', 'derived_empty',
  'closure_decomposition', 'closed_iff_derived', 'isolated_iff', 'isolated_set',
  'closed_derived', 'derived_open', 'derived_union', 'derived_single', 'frontier',
  'frontier_iff', 'frontier_closures', 'frontier_not_interior', 'closure_complement',
  'frontier_diff', 'closure_parts', 'partition_line', 'closed_frontier', 'frontier_complement',
  'open_iff_frontier', 'closed_iff_frontier', 'frontier_empty_iff', 'frontier_empty',
  'frontier_all', 'frontier_single', 'frontier_not_mono', 'segment_sub', 'endpoints',
  'interior_closed_segment', 'not_open_left', 'not_closed_left', 'segment_cases',
  'closure_segment', 'derived_segment', 'strict_derived_unionOf', 'segment_sandwich',
  'frontier_segment', 'frontier_closed_segment', 'left_interval', 'right_interval',
  'interior_empty', 'interior_all', 'interior_twice', 'interior_inter', 'interior_finite',
  'interior_union', 'interior_unionOf', 'interior_interOf', 'strict_interior_interOf',
  'frontier_union', 'frontier_inter', 'frontier_difference', 'frontier_interior',
  'frontier_closure', 'closure_punctured', 'strict_frontier_interior',
  'strict_frontier_closure', 'adjacent_union', 'adjacent_inter', 'strict_interior_union',
  'strict_frontier_pair', 'strict_examples', 'eta', 'squeezed_sequence', 'cofinal_radii',
  'scale_ball', 'closure_scale', 'derived_scale', 'frontier_scale', 'interior_scale',
  'exterior_scale', 'seqClosure', 'seq_graph', 'sub_seq', 'seq_sub', 'seq_mono', 'seq_empty',
  'seq_all', 'seq_acc', 'BothSides', 'sides_iff', 'seq_frontier', 'SeqClosed', 'SeqOpen',
  'closed_seq', 'open_seq', 'seq_open_all', 'seq_closed_empty', 'visits_seq', 'seq_union',
  'closed_of_seq', 'open_of_seq', 'Enumerates', 'enumerated_mem', 'enumerated_nonempty',
  'first_unique', 'firstValue', 'first_spec', 'Hits', 'hits_exist', 'approximate',
  'approximate_spec', 'approximate_hit', 'approximate_limit', 'seq_covered',
  'enumerated_closure', 'enumerated_acc', 'enumerated_closed', 'enumerated_open',
  'seq_dense_side', 'dense_sides', 'CountableChoice', 'under_countable_choice', 'image_iff',
  'enumeration_graph', 'seq_image', 'omegaFamily', 'omega_family', 'omega_value', 'omega_read',
  'GraphChoice', 'countable_choice_iff', 'three_pos', 'third', 'thirds', 'avoid', 'avoid_spec',
  'nested', 'nested_nontrivial', 'nested_step', 'missing_real', 'no_surjection',
  'no_two_enumerations', 'DenseSet', 'MeetsOpen', 'MeetsIntervals', 'dense_points',
  'dense_meets', 'meets_segments', 'dense_intervals', 'dense_opens', 'dense_superset',
  'dense_open_inter', 'dense_complement', 'dense_frontier', 'dense_pair', 'rationalLine',
  'rational_image', 'rationalList', 'rational_enumeration', 'RationalInterval', 'rationalBasis',
  'basis_mem', 'basis_open', 'dense_rationals', 'rational_in_open', 'rational_neighborhood',
  'open_rational_union', 'rational_approximants', 'seq_open_closure', 'translateQ',
  'translate_enumeration', 'translate_irrational', 'exists_irrational', 'dense_translate',
  'dense_irrationals', 'disjoint_dense', 'rational_sides', 'PartOperator', 'topology_operators',
  'encoded_ball', 'encoded_interior', 'encoded_seq', 'adherent_iff_inter', 'acc_iff_inter',
  'frontier_iff_inter', 'rational_union_graph')}
 summary=re.search(r'(?m)^PASS Chapter 15 dependencies: (\d+) roots, 21 modules$',chapter15_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter15),'Incomplete Chapter 15 dependency audit')
 need(decls<=set(chapter15) and all(set(a)<= {'propext','Quot.sound'} for a in chapter15.values()),'Chapter 15 axiom audit mismatch')
 print(f'PASS Chapter 15: {len(decls)} public declarations, {len(chapter15)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter16_log=logdir/'Chapter16Audit-strict.log'
 chapter16=logs(chapter16_log)
 decls={'TratadoAnalisis.Chapter16.'+n for n in (
  'Point', 'RFun', 'restrictFun', 'Near', 'HasLimit', 'Near.mono', 'Near.and', 'Near.witness',
  'HasLimit.restrict', 'limit_const', 'limit_id', 'HasLimit.unique', 'HasLimit.congr',
  'local_iff', 'change_point', 'argument', 'funTriple', 'argument_mem', 'arguments_cover',
  'funTriple_function', 'funTriple_value', 'funTriple_unique', 'readFun', 'read_triple',
  'triple_read', 'restrict_value', 'intoPart', 'intoPart_function', 'intoPart_value',
  'punctured', 'imageBall', 'image_ball_iff', 'limit_image_iff', 'punctured_acc', 'near_iff',
  'limit_iff', 'no_limit_isolated', 'punctured_local', 'triple_limit_iff', 'piece', 'piece_yes',
  'piece_no', 'Admissible', 'Admissible.inDomain', 'mapSeq', 'SequentialLimit',
  'HasLimit.sequential', 'violators', 'violators_family', 'violators_sub', 'violates_not_tends',
  'violations_of_failure', 'failure_iff', 'violators_admissible', 'first_violators',
  'enumerated_counterexample', 'enumerated_criterion', 'countable_choice_criterion',
  'rational_criterion', 'seqInto', 'seqInto_function', 'mapSeq_triple', 'admissible_graph',
  'sequential_graph', 'rationalSign', 'rationalSign_pos', 'rationalSign_nonpos',
  'rational_neighbors', 'rational_acc', 'rationalSign_no_limit', 'rationalSign_counterexample',
  'addFun', 'subFun', 'scaleFun', 'mulFun', 'absFun', 'HasLimit.bounded', 'HasLimit.add',
  'HasLimit.neg', 'HasLimit.sub', 'HasLimit.absolute', 'bounded_product_error', 'HasLimit.mul',
  'HasLimit.scale', 'HasLimit.above', 'HasLimit.below', 'HasLimit.separate', 'HasLimit.order',
  'strict_order_example', 'HasLimit.squeeze', 'nonzeroDomain', 'nonzero_sub', 'mem_nonzero',
  'nonzero_zero', 'nonzero_value', 'reciprocalFun', 'quotientFun', 'reciprocal_value',
  'quotient_value', 'reciprocal_unique', 'quotient_unique', 'HasLimit.separated',
  'HasLimit.nonzero', 'HasLimit.near_nonzeroDomain', 'HasLimit.acc_nonzero', 'reciprocal_error',
  'HasLimit.reciprocal', 'HasLimit.quotient', 'effective', 'effective_sub',
  'effective_preimage', 'innerFun', 'inner_mem', 'composeFun', 'innerTriple', 'inner_typed',
  'compose_triple', 'CenterValue', 'FullControl', 'full_of_center', 'center_iff', 'Avoids',
  'compose_avoiding', 'compose_center', 'avoid_of_mismatch', 'mismatch_iff', 'composition_iff',
  'effective_all', 'near_same', 'limit_same', 'direct_iff', 'whole_acc', 'punctured_whole_acc',
  'zeroFun', 'empty_effective', 'changedZero', 'changed_value', 'changed_limit',
  'composition_counterexample', 'leftDomain', 'rightDomain', 'left_sub', 'right_sub',
  'sides_union', 'sides_disjoint', 'sides_exclude', 'accumulation_sides', 'right_acc_example',
  'LeftLimit', 'RightLimit', 'left_distance', 'right_distance', 'left_iff', 'right_iff',
  'LeftLimit.unique', 'RightLimit.unique', 'near_of_active', 'active_sides', 'both_sides',
  'left_only', 'right_only', 'branches_iff', 'line_sides', 'jump', 'jump_neg', 'jump_nonneg',
  'jump_example', 'jump_change_point', 'jump_effective', 'jump_restricted', 'effective_example',
  'Direction', 'Beyond', 'Unbounded', 'AtTail', 'InfiniteAt', 'LimitTail', 'InfiniteTail',
  'unbounded_above_iff', 'unbounded_below_iff', 'AtTail.mono', 'AtTail.and', 'AtTail.witness',
  'LimitTail.unique', 'HasLimit.not_infinite', 'LimitTail.not_infinite',
  'infinite_at_incompatible', 'infinite_tail_incompatible', 'infinite_at_congr',
  'limit_tail_congr', 'infinite_tail_congr', 'orient', 'orient_twice', 'orient_zero',
  'orient_mag', 'orient_mul', 'beyond_iff', 'beyond_zero', 'ray_ne_zero', 'orient_upper',
  'upper_pos', 'small_recip', 'inverseRadius', 'inverse_beyond', 'inverseThreshold',
  'beyond_threshold', 'inverseDomain', 'inverse_positive', 'inverse_formula', 'inverse_mem',
  'inversePoint', 'invertArg', 'inverse_small', 'inverse_acc', 'tail_iff_near',
  'limit_tail_iff_zero', 'infinite_tail_iff_zero', 'ray', 'rayRecip', 'ray_positive',
  'orient_mem_ray', 'ray_unbounded', 'ray_acc', 'ray_recip_orient', 'reciprocal_at_zero',
  'reciprocal_at_infinity', 'LeftInfinite', 'RightInfinite', 'InfiniteAt.restrict',
  'infinite_same', 'inverse_right', 'tail_right_limit', 'tail_right_infinite',
  'reciprocal_limits', 'bounded_interval', 'numeralSet', 'numerals_unbounded', 'numeral_gap',
  'numerals_no_acc', 'Represents', 'operation_graphs')}
 summary=re.search(r'(?m)^PASS Chapter 16 dependencies: (\d+) roots, 20 modules$',chapter16_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter16),'Incomplete Chapter 16 dependency audit')
 need(decls<=set(chapter16) and all(set(a)<= {'propext','Quot.sound'} for a in chapter16.values()),'Chapter 16 axiom audit mismatch')
 print(f'PASS Chapter 16: {len(decls)} public declarations, {len(chapter16)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter17_log=logdir/'Chapter17Audit-strict.log'
 chapter17=logs(chapter17_log)
 decls={'TratadoAnalisis.Chapter17.'+n for n in (
  'ContAt', 'Cont', 'Uniform', 'BoundedFun', 'Separated', 'ContAt.restrict', 'Cont.restrict',
  'Uniform.restrict', 'BoundedFun.restrict', 'Uniform.cont', 'ContAt.limit',
  'continuous_at_iff', 'uniform_iff', 'uniform_empty', 'continuous_isolated',
  'continuous_of_not_acc', 'continuous_iff_limit', 'continuous_cases', 'discontinuous_spike',
  'spike_witness', 'continuous_pair', 'localImage', 'local_image_iff', 'image_contains_center',
  'continuous_image_iff', 'triple_continuous_iff', 'SeqContAt', 'seqCont_points',
  'ContAt.sequential', 'seq_range_iff', 'enumerates_triple', 'rational_enumeration_triple',
  'seqCont_graph', 'isolated_eventually_constant', 'contViolators', 'center_not_violator',
  'contViolators_eq', 'contViolators_family', 'cont_violations', 'first_violator_graph',
  'cont_failure_iff', 'cont_counterexample', 'enumerated_continuity', 'continuity_with_choice',
  'rational_continuity', 'RelativeOpen', 'RelativeClosed', 'RelativeOpen.sub', 'GoodBall',
  'relativeAmbient', 'relativeAmbient_union', 'relativeAmbient_open', 'relative_balls',
  'relative_closed_iff', 'relative_self', 'relative_empty', 'contAt_open_iff', 'cont_open_iff',
  'cont_open_graph', 'empty_continuity', 'relative_inclusion_example', 'preimage_complement',
  'cont_closed_iff', 'constFun', 'inclusion', 'basic_graphs', 'continuous_const',
  'continuous_inclusion', 'ContAt.bounded', 'ContAt.absolute', 'ContAt.separated',
  'ContAt.nonzero_domain', 'common_radius', 'halfRadius', 'dividedRadius', 'scaled_error',
  'add_close', 'mul_close', 'inverseTolerance', 'reciprocal_close', 'ContAt.add', 'ContAt.mul',
  'ContAt.scale', 'neg_scale', 'ContAt.neg', 'ContAt.sub', 'ContAt.reciprocal',
  'ContAt.quotient', 'ContAt.compose_all', 'ContAt.compose', 'Cont.add', 'Cont.sub',
  'Cont.scale', 'Cont.mul', 'Cont.absolute', 'Cont.reciprocal', 'Cont.quotient', 'Cont.compose',
  'Cont.compose_all', 'quotient_inclusion', 'sequence_from_triple', 'enumeration_from_triple',
  'seqCont_typed', 'continuity_from_surjection', 'Coeffs', 'powerFun', 'polyTerms', 'poly_term',
  'poly_tail', 'polyPrefix', 'polynomial', 'rationalFun', 'poly_zero', 'poly_step',
  'polynomial_constant', 'polynomial_restrict', 'continuous_power', 'continuous_prefix',
  'continuous_polynomial', 'continuous_rational', 'zero_denominator', 'coeffDomain',
  'mem_coeff', 'coeffGraph', 'coeff_function', 'coeff_value', 'readCoeffs', 'coeff_read',
  'read_coeff_graph', 'terms_graph', 'polynomial_graph', 'polynomial_from_triple',
  'power_separation', 'nonnegativeRay', 'nonnegative_encode', 'rootRadius', 'rootFun',
  'rootFun_value', 'rootFun_spec', 'root_modulus', 'uniform_root', 'continuous_root',
  'continuous_radical', 'circleRadicand', 'semicircle_domain', 'continuous_semicircle',
  'enlarged', 'uniform_of_lipschitz', 'uniform_const', 'uniform_inclusion', 'Uniform.add',
  'Uniform.scale', 'Uniform.neg', 'Uniform.sub', 'Uniform.absolute', 'Uniform.mul',
  'Uniform.reciprocal', 'Separated.bounded_reciprocal', 'Uniform.quotient',
  'Uniform.compose_all', 'Uniform.compose', 'BoundedDomain', 'bounded_inclusion_iff',
  'bounded_const', 'BoundedFun.add', 'BoundedFun.mul', 'BoundedFun.scale',
  'BoundedFun.quotient', 'bounded_uniform_power', 'power_bound', 'polynomial_bound',
  'bounded_uniform_prefix', 'bounded_uniform_polynomial', 'uniform_rational', 'rational_domain',
  'squareFun', 'unitDomain', 'unitRecip', 'diff_squares', 'square_witness',
  'square_not_uniform', 'unitRecip_witness', 'unitRecip_not_uniform', 'continuous_square',
  'square_lipschitz', 'uniform_square_restrict', 'continuous_unitRecip', 'line_unbounded',
  'unit_not_separated', 'inverse_not_uniform', 'nonuniform_examples', 'quadraticCoeffs',
  'linearCoeffs', 'quadratic_value', 'linear_value', 'square_minus_two', 'puncturedQuotient',
  'punctured_domain', 'punctured_value', 'continuous_punctured', 'cancellation_distinct',
  'cont_iff_limits', 'uniform_criteria', 'rational_sub', 'restrict_rational',
  'rational_on_bounded')}
 summary=re.search(r'(?m)^PASS Chapter 17 dependencies: (\d+) roots, 16 modules$',chapter17_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter17),'Incomplete Chapter 17 dependency audit')
 need(decls<=set(chapter17) and all(set(a)<= {'propext','Quot.sound'} for a in chapter17.values()),'Chapter 17 axiom audit mismatch')
 print(f'PASS Chapter 17: {len(decls)} public declarations, {len(chapter17)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter18_log=logdir/'Chapter18Audit-strict.log'
 chapter18=logs(chapter18_log)
 decls={'TratadoAnalisis.Chapter18.'+n for n in (
  'exists_sup', 'approach_sup', 'compact_interval', 'Compact.relativeClosed', 'Compact.inter_closed',
  'compact_closedSegment', 'compact_segment_union', 'imageSet_graph', 'open_lift', 'compact_image',
  'compact_image_restrict', 'image_closed_bounded', 'bounded_on_compact', 'compact_interval_range',
  'closed_segment_range', 'closed_segment_graph', 'Separation', 'Connected', 'separation_iff',
  'Separation.symm', 'Separation.complement', 'connected_iff_clopen', 'connected_empty',
  'connected_singleton', 'Interval', 'interval_empty', 'interval_singleton', 'interval_closedSegment',
  'interval_line', 'interval_segment', 'interval_leftHalf', 'interval_rightHalf', 'interval_rays',
  'neg_one_lt_zero', 'interval_iff_strict', 'interval_connected', 'gap_separation',
  'connected_interval', 'connected_iff_interval', 'disconnected_pair', 'disconnected_punctured',
  'relative_inter_sub', 'connected_union', 'interval_union', 'relative_preimage', 'Separation.preimage',
  'connected_image', 'connected_restrict_image', 'interval_image', 'interval_restrict_image',
  'square_preimage', 'disconnected_preimage', 'imageSet', 'Covers', 'Subcover', 'Compact',
  'compact_empty', 'compact_singleton', 'compact_union', 'compact_list_union', 'finite_min',
  'exists_inf', 'closed_sup_mem', 'closed_inf_mem', 'compact_extrema', 'weierstrass',
  'weierstrass_restrict', 'weierstrass_segment', 'empty_extrema', 'compact_separation',
  'compact_positive', 'nonzero_full', 'reciprocal_bound', 'compact_quotients', 'FiniteSet', 'Listed',
  'finite_empty', 'FiniteSet.adjoin', 'FiniteSet.listed', 'finite_of_list', 'finite_iff_listed',
  'FiniteSet.subset', 'FiniteSet.union', 'expanding', 'expanding_segment', 'expanding_open',
  'expanding_mono', 'finite_index_bound', 'expanding_bound', 'expanding_no_subcover',
  'expanding_covers', 'expanding_graph', 'Compact.natural_subcover', 'not_compact_univ',
  'no_common_radius', 'Compact.bounded', 'Compact.closed', 'heine_borel', 'open_segment_example',
  'compact_pair', 'ControlPair', 'controlBall', 'control_cover', 'control_pair', 'heine_cantor',
  'heine_cantor_restrict', 'uniform_closed_bounded', 'uniform_closedSegment', 'uniform_closed_restrict',
  'bounded_alone', 'closed_alone', 'subset_nonzero', 'uniform_compact_quotients', 'finite_indices',
  'indexSet', 'indexSet_mem', 'finite_subcover_iff', 'indexed_covers', 'Compact.indexed',
  'compact_finite', 'lift_subcover', 'compact_indexed_iff', 'BetweenValues', 'StrictBetween',
  'interval_between', 'strict_between_bounds', 'intermediate_value', 'intermediate_closed',
  'intermediate_strict', 'zero_of_sign_change', 'two_point_inclusion', 'signJump', 'jump_image',
  'jump_discontinuous', 'SeqCompact', 'seqCompact_graph', 'seqCompact_empty', 'SeqCompact.seqClosed',
  'Compact.sequential', 'outside', 'outside_family', 'SeqCompact.bounded', 'SeqCompact.closed',
  'sequential_heine_borel')}
 summary=re.search(r'(?m)^PASS Chapter 18 dependencies: (\d+) roots, 13 modules$',chapter18_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter18),'Incomplete Chapter 18 dependency audit')
 need(decls<=set(chapter18) and all(set(a)<= {'propext','Quot.sound'} for a in chapter18.values()),'Chapter 18 axiom audit mismatch')
 print(f'PASS Chapter 18: {len(decls)} public declarations, {len(chapter18)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter19_log=logdir/'Chapter19Audit-strict.log'
 chapter19=logs(chapter19_log)
 decls={'TratadoAnalisis.Chapter19.'+n for n in (
  'Factor', 'Factor.deriv', 'factor_rule', 'extension', 'extension_eq', 'Deriv.factor',
  'Deriv.cont', 'Deriv.add', 'Deriv.scale', 'Deriv.neg', 'Deriv.sub', 'Deriv.mul', 'deriv_affine',
  'Deriv.square', 'deriv_square', 'slope_graph', 'linearization', 'residual', 'FirstOrder',
  'residual_center', 'residual_slope', 'first_order_iff', 'FirstOrder.unique', 'Deriv.local_bound',
  'affine_exact', 'square_residual', 'puncture', 'puncture_sub', 'puncture_acc', 'diff_ne', 'slope',
  'slope_spec', 'slope_eq', 'Deriv', 'DifferentiableAt', 'Deriv.acc', 'Deriv.unique', 'deriv_iff',
  'deriv_rule', 'derivative', 'derivative_spec', 'Deriv.restrict', 'Deriv.congr',
  'deriv_from_slope', 'deriv_const', 'deriv_inclusion', 'derivative_characterization',
  'affine_numerator', 'fractional_affine', 'square_nn', 'square_plus_one', 'rational_square',
  'isolated_composition', 'inverse_zero_slope', 'compact_counterexample', 'separatedRays', 'Touch',
  'touch_rule', 'touching', 'touching_spec', 'touching_injective', 'rayOrigin', 'touching_near',
  'inverse_discontinuous', 'inverse_rule', 'inverseReal', 'img', 'inverse_left', 'image_induction',
  'inverse_mem', 'inverse_right', 'inverse_unique', 'image_acc', 'inverse_preimage', 'inverse_cont',
  'inverse_deriv', 'inverse_compact_deriv', 'LeftDeriv', 'RightDeriv', 'left_deriv_iff',
  'right_deriv_iff', 'side_acc_left', 'side_acc_right', 'LeftDeriv.unique', 'RightDeriv.unique',
  'active_derivatives', 'derivative_endpoints', 'side_cont', 'mag_sides', 'mag_restricted',
  'local_acc', 'quotient_increment', 'quotient_coefficient', 'Deriv.quotient', 'Deriv.reciprocal',
  'Deriv.compose_all', 'Deriv.compose',)}
 summary=re.search(r'(?m)^PASS Chapter 19 dependencies: (\d+) roots, 9 modules$',chapter19_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter19),'Incomplete Chapter 19 dependency audit')
 need(decls<=set(chapter19) and all(set(a)<= {'propext','Quot.sound'} for a in chapter19.values()),'Chapter 19 axiom audit mismatch')
 print(f'PASS Chapter 19: {len(decls)} public declarations, {len(chapter19)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter20_log=logdir/'Chapter20Audit-strict.log'
 chapter20=logs(chapter20_log)
 decls={'TratadoAnalisis.Chapter20.'+n for n in (
  'crossFun', 'cross_endpoints', 'cross_cont', 'cross_deriv', 'cauchy_mean', 'cauchy_quotient',
  'opposite_deriv_zero', 'oriented_zero', 'deriv_tilt', 'darboux_segment', 'darboux',
  'nonvanishing_sign', 'threshold', 'threshold_pos', 'origin', 'cell_points', 'ridgeDeriv',
  'ridge_deriv_spec', 'steep_point', 'discontinuous_derivative', 'cube', 'endpoint_derivatives',
  'cube_not_extreme', 'cube_derivative', 'droppedEnd', 'cusp', 'cusp_lipschitz', 'cusp_endpoints',
  'vertex', 'cusp_zero', 'cusp_not_derivable', 'cusp_no_zero', 'dropped_deriv', 'dropped_ends',
  'dropped_not_cont', 'identity_no_zero', 'dropped_no_zero', 'LocalMin', 'LocalMax', 'LocalExtreme',
  'StrictLocalMin', 'StrictLocalMax', 'GlobalExtreme', 'GlobalExtreme.localExtreme',
  'interior_sides', 'segment_interior', 'segment_acc', 'left_acc', 'right_acc', 'left_slope_limit',
  'right_slope_limit', 'slope_right_sign', 'slope_left_sign', 'min_left', 'min_right', 'max_left',
  'max_right', 'fermat', 'fermat_segment', 'diff_eq_zero', 'increment', 'secantSlope',
  'secant_spec', 'secant', 'secant_affine', 'secant_zeros', 'secant_cont', 'secant_deriv',
  'lagrange', 'lagrange_sub', 'mean_increment', 'LipschitzWith', 'Lipschitz',
  'LipschitzWith.uniform', 'LipschitzWith.zero', 'span_bound', 'LipschitzWith.oscillation',
  'LipschitzWith.endpoint', 'LipschitzWith.deriv_bound', 'increment_bounds',
  'bounded_deriv_lipschitz', 'lipschitz_iff', 'interiorDerivative', 'interiorDerivative_graph',
  'Band', 'band_acc', 'meshWidth', 'cell', 'mesh_start', 'mesh_factor', 'mesh_pos', 'mesh_step',
  'mesh_anti', 'mesh_top', 'cell_sub', 'cellCoord', 'hump', 'branch', 'coord_spec', 'coord_left',
  'coord_right', 'coord_bounds', 'hump_zero', 'branch_zero', 'product_unit', 'branch_bound',
  'branch_compatible', 'cell_cover', 'ridge_rule', 'ridge', 'ridge_spec', 'Nondecreasing',
  'Nonincreasing', 'Increasing', 'Decreasing', 'MonotoneFun', 'StrictMonotoneFun', 'AllDeriv',
  'SomeDerivBetween', 'increment_sign', 'nondecreasing_deriv', 'nonincreasing_deriv',
  'monotonicity', 'zero_iff_constant', 'no_flat_segment', 'increasing_iff', 'decreasing_iff',
  'between_ball', 'cancel_increment', 'subtract_increments', 'minus_times', 'mag_term',
  'taylor_bound', 'peano_identity', 'taylor_peano', 'patch_deriv', 'branch_derivative',
  'branch_flat', 'ridge_node', 'ridge_origin', 'ridge_differentiable', 'InteriorDiff', 'lo', 'hi',
  'sub_segment', 'sub_closed', 'left_point', 'right_point', 'interior_of_ne', 'restrict_cont',
  'restrict_diff', 'recover_deriv', 'nonconstant_interior_extreme', 'interior_extreme', 'rolle',
  'rolle_zeros', 'rolle_sub', 'strict_interior', 'strict_nest', 'auxiliary', 'auxiliary_center',
  'auxiliary_cont', 'auxiliary_first', 'auxiliary_next', 'rolle_between', 'iterated_rolle',
  'divided_power_ne', 'taylor_lagrange', 'fac', 'fac_unique', 'fac_pos', 'facReal', 'fac_zero',
  'fac_step', 'fac_positive', 'invFac', 'invFac_pos', 'invFac_cancel', 'invFac_zero', 'invFac_step',
  'DiffChain', 'extendChain', 'extendChain_value', 'nextChain', 'DiffChain.next', 'DiffChain.prev',
  'shiftPower', 'dividedPower', 'taylorPiece', 'taylorPolynomial', 'taylorCoeffs',
  'taylor_polynomial_value', 'piece_zero', 'piece_step', 'divided_power_center', 'taylor_center',
  'shift_cont', 'piece_cont', 'shift_deriv', 'divided_power_deriv', 'piece_deriv',)}
 summary=re.search(r'(?m)^PASS Chapter 20 dependencies: (\d+) roots, 15 modules$',chapter20_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter20),'Incomplete Chapter 20 dependency audit')
 need(decls<=set(chapter20) and all(set(a)<= {'propext','Quot.sound'} for a in chapter20.values()),'Chapter 20 axiom audit mismatch')
 print(f'PASS Chapter 20: {len(decls)} public declarations, {len(chapter20)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter21_log=logdir/'Chapter21Audit-strict.log'
 chapter21=logs(chapter21_log)
 decls={'TratadoAnalisis.Chapter21.'+n for n in (
  'exact_constant', 'integral_constant', 'HasIntegral.mono', 'sum_small', 'HasIntegral.add',
  'neg_anti_el', 'neg_sum_el', 'Bracket.neg', 'HasIntegral.neg', 'HasIntegral.sub',
  'Bracket.scale_nn', 'HasIntegral.scale_nn', 'HasIntegral.scale', 'HasIntegral.linear',
  'HasIntegral.nonneg', 'Cut.exact', 'Darboux.refine', 'Darboux.nonnegative', 'Darboux.gap_bound',
  'Cut.gap', 'LocalExtrema.oscillation', 'cell_distance', 'Darboux.oscillation', 'uniform_gap',
  'integrable_uniform', 'integrable_cont', 'integrable_polynomial', 'integrable_rational',
  'Controls', 'BoundedOn', 'Bracket', 'Gap', 'HasIntegral', 'Integrable', 'seg_sub', 'Controls.sub',
  'BoundedOn.sub', 'sum_width', 'add_gap', 'diff_mono', 'Bracket.order', 'Bracket.cut', 'overlay',
  'Bracket.compare', 'Bracket.cross', 'Bracket.add', 'StrictGap', 'darboux_criterion',
  'Darboux.persist', 'strict_extrema', 'integral_error', 'Bracket.tighten', 'lowerSums',
  'upperSums', 'LowerIntegral', 'UpperIntegral', 'darboux_bounds', 'darboux_extrema',
  'darboux_approx', 'HasIntegral.gap', 'le_by_radii', 'HasIntegral.trap', 'HasIntegral.bounds',
  'HasIntegral.determine', 'HasIntegral.unique', 'hasIntegral_iff', 'integrable_of_gap',
  'LocalExtrema', 'local_extrema', 'LocalExtrema.mono', 'Darboux', 'darboux_exists',
  'Darboux.bracket', 'Darboux.mono', 'Darboux.unique', 'Darboux.global', 'OscillationSum',
  'Darboux.oscillation_sum', 'LocalExtrema.add', 'Darboux.add', 'LocalExtrema.neg',
  'LocalExtrema.scale_pos', 'Darboux.scale_pos', 'Darboux.neg', 'Darboux.scale_neg',
  'darboux_constant', 'dirichlet', 'stepFun', 'dirichlet_bounds', 'dirichlet_gap',
  'dirichlet_not_integrable', 'step_left', 'step_right', 'step_bounds', 'step_increasing',
  'step_discontinuous', 'step_integral_left', 'step_integral', 'integral_singleton',
  'Bracket.congr', 'HasIntegral.congr', 'HasIntegral.restrict', 'segment_either', 'BoundedOn.join',
  'HasIntegral.join', 'Gap.cut', 'HasIntegral.split', 'integrable_split', 'Integrable.subsegment',
  'integral_rule', 'integral', 'integral_spec', 'Partition.joints', 'Partition.cells',
  'Partition.cells_join', 'mesh_inherit', 'gap_by_mesh', 'Bracket.zero', 'Bracket.optimal',
  'HasIntegral.fine_gap', 'Increasing', 'Decreasing', 'Increasing.extrema', 'Decreasing.extrema',
  'Increasing.telescoping', 'integrable_increasing', 'integrable_decreasing', 'Partition.tail',
  'Partition.nodes', 'Partition.tail_bounds', 'Partition.tail_last', 'Partition.nodes_mem',
  'Partition.nodes_strict', 'Partition.nodes_length', 'strict_list_unique',
  'ordinal_index', 'listTriple', 'listTriple_mem', 'listTriple_at', 'listTriple_inj',
  'Partition.nodes_sub', 'Partition.nodeTriple', 'Partition.code', 'Partition.typed',
  'Partition.code_eq_iff', 'partition_of_nodes', 'Partition.nodes_form', 'partitionAmbient',
  'partitionSet', 'Partition.code_mem', 'partitions_iff', 'Partition.cover', 'Cell', 'Cell.bounds',
  'Cell.interior_unique', 'partitionSet_iff', 'Labelled', 'tagged_iff_labelled', 'Labelled.length',
  'Labelled.sub', 'Labelled.change', 'tagSet', 'TaggedValue', 'TaggedValue.mem', 'tagged_graph',
  'tagSet_nonempty', 'Labelled.unique', 'TaggedValue.unique', 'tag_value',
  'Partition.nodes_unique', 'Partition', 'Partition.lt', 'Partition.sum', 'Partition.All',
  'Partition.Some', 'Fine', 'Mesh', 'Partition.widths', 'Partition.weaken', 'Partition.pick',
  'Partition.mesh', 'Mesh.unique', 'Mesh.fine_iff', 'Partition.telescope', 'Partition.integral_sum',
  'small_factor', 'equal_width', 'fine_partition', 'Partition.Node', 'Refines', 'Partition.ends',
  'Partition.node_mem', 'Cut', 'Partition.cut', 'Cut.nodes', 'Cut.width', 'common_refinement',
  'Cut.inherited', 'upperDomain', 'integralMap', 'integralMap_graph', 'Tagged', 'TagLimit',
  'tagged_exists', 'Tagged.trap', 'LocalExtrema.near', 'Darboux.tag_approx',
  'HasIntegral.tag_limit', 'TagLimit.unique', 'tagged_iff', 'Variation', 'monotone_variation',
  'Variation.bound', 'Variation.equal_width',)}
 summary=re.search(r'(?m)^PASS Chapter 21 dependencies: (\d+) roots, 19 modules$',chapter21_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter21),'Incomplete Chapter 21 dependency audit')
 need(decls<=set(chapter21) and all(set(a)<= {'propext','Quot.sound'} for a in chapter21.values()),'Chapter 21 axiom audit mismatch')
 print(f'PASS Chapter 21: {len(decls)} public declarations, {len(chapter21)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter22_log=logdir/'Chapter22Audit-strict.log'
 chapter22=logs(chapter22_log)
 decls={'TratadoAnalisis.Chapter22.'+n for n in (
  'accum', 'accum_spec', 'accum_endpoints', 'accum_increment', 'accum_bounds', 'accum_mean',
  'accum_lipschitz_bound', 'accum_lipschitz', 'accum_uniform', 'accum_reconstruction',
  'accum_linear', 'accum_base', 'accum_injective', 'square_maps', 'reflection_maps', 'round_trip',
  'reversed_example', 'translate_error', 'ball_between', 'accum_oscillation', 'accum_deriv',
  'interval_acc', 'accum_primitive', 'continuous_primitive', 'Primitive', 'primitive_bracket',
  'newton_leibniz', 'Primitive.increment', 'Primitive.difference', 'Primitive.cont',
  'Primitive.deriv', 'product_primitive', 'by_parts', 'by_parts_cont', 'integral_identity',
  'accum_step', 'step_angle', 'pullback', 'pullback_cont', 'accum_chain', 'substitution',
  'substitution_ordered', 'substitution_reverse', 'substitution_cont',)}
 summary=re.search(r'(?m)^PASS Chapter 22 dependencies: (\d+) roots, 8 modules$',chapter22_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter22),'Incomplete Chapter 22 dependency audit')
 need(decls<=set(chapter22) and all(set(a)<= {'propext','Quot.sound'} for a in chapter22.values()),'Chapter 22 axiom audit mismatch')
 print(f'PASS Chapter 22: {len(decls)} public declarations, {len(chapter22)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter23_log=logdir/'Chapter23Audit-strict.log'
 chapter23=logs(chapter23_log)
 decls={'TratadoAnalisis.Chapter23.'+n for n in (
  'three_errors', 'UniformLimit.contAt', 'UniformLimit.cont', 'local_uniform_contAt',
  'UniformLimit.uniform', 'FunSeq', 'atPoint', 'restrictSeq', 'Pointwise', 'UniformLimit',
  'UniformCauchy', 'UniformLimit.pointwise', 'uniform_empty', 'UniformLimit.restrict',
  'UniformLimit.cauchy', 'UniformCauchy.restrict', 'UniformCauchy.atPoint',
  'UniformCauchy.of_pointwise', 'cauchy_union', 'Pointwise.unique', 'UniformLimit.unique',
  'pointwise_iff', 'UniformCauchy.pointwise_limit', 'uniform_cauchy', 'darboux_delta',
  'darboux_perturbation', 'drifting', 'no_anchor', 'signedUnit', 'denominator', 'denominator_pos',
  'denominator_domain', 'flatten', 'flatten_cont', 'flatten_bound', 'flatten_uniform',
  'flatten_differentiable', 'origin', 'flattenDerivatives', 'flatten_derivative_seq',
  'derivative_origin', 'derivatives_not_uniform', 'DerivativeSeq', 'increment_control',
  'anchored_limit', 'limit_increment', 'slope_control', 'differentiate_limit', 'unitInterval',
  'rightEnd', 'stepAtOne', 'power_pointwise', 'step_discontinuous', 'power_not_uniform',
  'differences', 'telescope', 'power_series_example', 'harmonicConstants', 'harmonic_example',
  'numeralDomain', 'harmonicPeaks', 'peaks_nonnegative', 'peaks_partial', 'm_not_necessary',
  'unique_uniform_sum', 'functionsOn', 'familyTriple', 'family_mem', 'family_term',
  'evaluation_unique', 'pointwise_graph', 'limit_triple_unique', 'difference_controls',
  'perturb_bounded', 'perturb_bracket', 'perturb_gap', 'length_scale', 'UniformLimit.integrable',
  'integral_error', 'integral_limit', 'integral_interchange', 'accumulated_uniform',
  'integrate_partial', 'dominated_integral', 'PointwiseAbsolute', 'UniformAbsolute',
  'block_absolute', 'block_majorant', 'PointwiseAbsolute.summable', 'UniformAbsolute.summable',
  'weierstrass_test', 'series_remainder', 'majorant_remainder', 'dominated_cont', 'partialSums',
  'partial_zero', 'partial_step', 'partial_unique', 'partial_cont', 'PointwiseSummable',
  'UniformSummable', 'magnitudes', 'pointwise_series', 'seriesSum', 'seriesSum_spec',
  'UniformSummable.pointwise', 'UniformSummable.sum_limit', 'functionBlock', 'block_value',
  'block_single', 'partial_join', 'UniformBlocks', 'UniformSummable.blocks',
  'uniform_series_cauchy', 'UniformSummable.terms', 'positivePart', 'positive_yes', 'positive_no',
  'tent', 'tent_cont', 'tent_left', 'tent_right', 'tent_zero', 'tentSeq', 'tentSeq_cont',
  'tentSeq_pointwise', 'tent_area', 'tentSeq_integral', 'integral_counterexample',)}
 summary=re.search(r'(?m)^PASS Chapter 23 dependencies: (\d+) roots, 12 modules$',chapter23_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter23),'Incomplete Chapter 23 dependency audit')
 need(decls<=set(chapter23) and all(set(a)<= {'propext','Quot.sound'} for a in chapter23.values()),'Chapter 23 axiom audit mismatch')
 print(f'PASS Chapter 23: {len(decls)} public declarations, {len(chapter23)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 chapter24_log=logdir/'Chapter24Audit-strict.log'
 chapter24=logs(chapter24_log)
 decls={'TratadoAnalisis.Chapter24.'+n for n in (
  'InfinitelyDifferentiable', 'taylorSeq', 'truncations', 'errors', 'Represents', 'AnalyticAt',
  'Analytic', 'truncations_eq', 'errors_center', 'errors_mag', 'errors_iff', 'uniform_errors_iff',
  'errors_sum', 'represented_coeffs', 'analytic_iff', 'uniform_taylor', 'right_offset',
  'left_offset', 'right_term', 'left_term', 'mag_alternate', 'endpoint_absolute',
  'endpoint_conditional', 'radial', 'radial_right', 'radial_left', 'radial_mag', 'quadratic_lower',
  'quadratic_not_null', 'radial_radius', 'harmonic_bounds', 'alt_alt', 'neither_endpoint',
  'harmonic_radius', 'left_endpoint_only', 'right_endpoint_only', 'both_endpoints', 'evenOnly',
  'evenOnly_even', 'evenOnly_odd', 'evenOnly_alternate', 'evenOnly_sums', 'evenOnly_conditional',
  'both_conditional', 'boundary_pair', 'endpointSet', 'convergence_split', 'endpoint_cases',
  'convergence_shapes', 'term', 'convergence', 'terms', 'powerSum', 'powerSum_spec',
  'powerSum_unique', 'center_sum', 'center_converges', 'distances', 'InteriorRadius',
  'FiniteRadius', 'InfiniteRadius', 'formalDeriv', 'linear_sum_bound', 'linear_absorption',
  'derivative_bound', 'summable_of_geometric', 'derivative_converges', 'original_converges',
  'zero_argument', 'derivative_interior', 'same_finite_radius', 'same_infinite_radius',
  'derivative_error', 'LineFun', 'LinePoint', 'invFac_fixed', 'invFac_positive_series',
  'invFac_entire', 'invFac_domain', 'auxExp', 'auxExp_sum', 'auxExp_deriv', 'auxExp_bound',
  'auxExp_one', 'LineSeq', 'flatOp', 'flatIter', 'flatOp_zero', 'flatOp_deriv', 'flatOp_succ',
  'flat_term_deriv', 'flatFamily', 'flat_chain', 'flat_family_start', 'flat_smooth',
  'flat_vanishes', 'flat_coefficients', 'zero_sums', 'flat_taylor', 'flat_not_analytic', 'invLine',
  'auxDen', 'flat', 'flatTerm', 'flat_step', 'flat_start', 'invLine_eq', 'invLine_pos',
  'total_recip_deriv', 'invLine_deriv', 'den_pos', 'flat_eq', 'flat_pos', 'flat_zero',
  'flat_term_zero', 'flat_cancel', 'flat_deriv_pos', 'flat_domination', 'flat_decay',
  'flat_term_bound', 'flat_term_origin', 'GrowthBound', 'radial_closed', 'growth_radius',
  'smooth_finite', 'growth_estimate', 'geometric_errors', 'growth_uniform', 'analytic_of_growth',
  'tail_above', 'finite_radius_of_threshold', 'center_offset', 'root_evaluation', 'term_root',
  'evaluated_magnitude', 'roots_unbounded_radius', 'hadamard_inside', 'hadamard_outside',
  'hadamard_zero', 'hadamard_positive', 'cauchy_hadamard', 'unchanged_tail', 'same_radii',
  'same_distances', 'primitiveTerm', 'integrated', 'primitiveTerms', 'primitive_cont',
  'primitive_deriv', 'interval_radius', 'radius_pair', 'monomial_integral', 'power_integral',
  'integral_tail', 'iterateCoeffs', 'iterates_unique', 'formal_operator', 'factorial_coefficient',
  'iterated_formula', 'iterated_center', 'iterated_radius', 'iterated_uniform', 'power_chain',
  'recover_coefficients', 'smooth_unique', 'coefficients_unique', 'taylor_partial',
  'derivative_partial', 'next_uniform', 'restrict_deriv_back', 'local_segment',
  'closed_power_deriv', 'power_deriv', 'series_graph', 'primitive_bound', 'primitive_center',
  'primitive_uniform', 'primitive_exists', 'primitive_tail', 'primitive_partial_deriv',
  'primitive_derivative', 'primitive_ordered', 'normalized_integrals', 'normalized_unique',
  'evaluated_bound', 'radius_majorant', 'finite_radius_iff', 'interior_absolute',
  'radius_classification', 'FiniteRadius.exclusive', 'radius_domain', 'smaller_distance',
  'roots_powers', 'zero_radius_example', 'infinite_radius_example', 'scaled_geometric',
  'prescribed_example', 'oscillatingBase', 'oscillating', 'oscillating_roots', 'oscillating_even',
  'oscillating_odd', 'half_below_two', 'oscillating_not_convergent', 'oscillating_sup',
  'oscillating_radius', 'SmoothChain', 'SmoothChain.restrict', 'inside_smaller', 'inside_larger',
  'radial_bound', 'power_bound_on', 'centered_cont', 'scaled_geo_nn', 'geo_error',
  'scaled_geo_sums', 'radial_uniform', 'radial_convergence', 'radial_sum', 'radial_error',
  'radial_segment', 'interior_cont', 'geometric_not_uniform',)}
 summary=re.search(r'(?m)^PASS Chapter 24 dependencies: (\d+) roots, 20 modules$',chapter24_log.read_text(encoding='utf-8-sig'))
 need(summary and int(summary[1])==len(chapter24),'Incomplete Chapter 24 dependency audit')
 need(decls<=set(chapter24) and all(set(a)<= {'propext','Quot.sound'} for a in chapter24.values()),'Chapter 24 axiom audit mismatch')
 print(f'PASS Chapter 24: {len(decls)} public declarations, {len(chapter24)} including private/generated helpers; zero Choice/sorryAx/own axioms',flush=True)
 reverse_triangle=logs(logdir/'ReverseTriangleAudit-strict.log')
 decls={'TratadoAnalisis.AbstractCompleteness.AbsoluteValue.TA_COR_00010_'+n for n in ('reverse_triangle','reverse_triangle_exists')}
 need(set(reverse_triangle)==decls and all(set(a)<= {'propext','Quot.sound'} for a in reverse_triangle.values()),'TA-COR-00010 axiom audit mismatch')
 print('PASS TA-COR-00010: complete statement; zero Choice/sorryAx/own axioms',flush=True)
 int_trichotomy=logs(logdir/'IntegerTrichotomyAudit-strict.log')
 prefix='TratadoAnalisis.Integers.Trichotomy.'
 decls={prefix+n for n in ('intClassOfCodes','compareIntCodes','IntComparisonHolds',
  'TA_COR_00006_compare_codes_spec','compareIntCodes_congr','compareIntCodes_respects_intRel',
  'TA_COR_00006_int_trichotomy')}
 need(set(int_trichotomy)==decls and int_trichotomy[prefix+'compareIntCodes']==()
  and all(set(a)<= {'propext','Quot.sound'} for a in int_trichotomy.values()),'TA-COR-00006 axiom audit mismatch')
 print('PASS TA-COR-00006: executable integer comparison and representative invariance; zero Choice/sorryAx/own axioms',flush=True)
 rat_trichotomy=logs(logdir/'RationalTrichotomyAudit-strict.log')
 prefix='TratadoAnalisis.Rationals.ExecutableTrichotomy.'
 executable={prefix+n for n in ('FractionCodes','mulIntCodes','normalizeDenominator','compareRatCodes')}
 decls=executable | {prefix+n for n in ('ratPairOfCodes','ratClassOfCodes','RatComparisonHolds',
  'ratClassOfCodes_mem','ratClassOfCodes_eq_iff_products','normalizeDenominator_pos',
  'normalizeDenominator_class','TA_PRO_00172_compare_codes_spec','compareRatCodes_congr',
  'compareRatCodes_respects_ratRel','exists_fractionCodes_of_mem','TA_PRO_00172_rat_trichotomy')}
 need(set(rat_trichotomy)==decls and all(not rat_trichotomy[n] for n in executable)
  and all(set(a)<= {'propext','Quot.sound'} for a in rat_trichotomy.values()),'TA-PRO-00172 axiom audit mismatch')
 print('PASS TA-PRO-00172: executable rational comparison and representative invariance; zero Choice/sorryAx/own axioms',flush=True)
 four_ways=logs(logdir/'CompletenessFourWaysAudit-strict.log')
 decls={'TratadoAnalisis.AbstractCompleteness.Equivalences.'+n for n in ('HasInfimumProperty','HasInfimumPropertyPositive','supremum_from_infimum_positive','infimum_from_supremum_positive','TA_COR_00014_four_completeness_formulations_positive','TA_COR_00014_four_completeness_formulations')}
 need(set(four_ways)==decls and all(set(a)<= {'propext','Quot.sound'} for a in four_ways.values()),'TA-COR-00014 axiom audit mismatch')
 print('PASS TA-COR-00014: positive and editorial equivalences; zero Choice/sorryAx/own axioms',flush=True)
 indexed_family=logs(logdir/'IndexedFamilyAudit-strict.log')
 decls={'TratadoAnalisis.Foundations.IndexedFamily.'+n for n in (
  'IsIndexedFamily','IsIndexedSetFamily','indexedSetFamily_value_exists_unique','indexedFamilyRange',
  'mem_indexedFamilyRange_iff','mem_indexedFamilyRange_graph_iff','indexedUnion','indexedInter',
  'mem_indexedUnion_iff','mem_indexedInter_iff','indexedUnion_subset','indexedFamily_empty')}
 need(set(indexed_family)==decls and all(set(a)<= {'propext','Quot.sound'} for a in indexed_family.values()),'TA-DEF-00024 axiom audit mismatch')
 print('PASS TA-DEF-00024: union and ambient intersection of indexed families, including empty index; zero Choice/sorryAx/own axioms',flush=True)
 binary_quotient=logs(logdir/'BinaryQuotientAudit-strict.log')
 decls={'TratadoAnalisis.Foundations.BinaryQuotient.'+n for n in (
  'EquivalenceOn','classOf','classOf_eq_iff','quotientSet','mem_quotientSet_iff',
  'RespectsBinaryQuotient','binaryQuotientRule','binaryQuotientLift','binaryQuotientLift_value_iff',
  'binaryQuotientLift_factor','TA_THM_00023_binary_quotient')}
 decls.update('_private.tests.BinaryQuotientAudit.0.'+n for n in (
  'historical_operation_descends','intAddGraph_is_quotient_lift','intMulGraph_is_quotient_lift'))
 need(set(binary_quotient)==decls and all(set(a)<= {'propext','Quot.sound'} for a in binary_quotient.values()),'TA-THM-00023 axiom audit mismatch')
 print('PASS TA-THM-00023: unique binary descent and integer graph agreement; zero Choice/sorryAx/own axioms',flush=True)
 unary_quotient=logs(logdir/'UnaryQuotientAudit-strict.log')
 decls={'TratadoAnalisis.Foundations.FunctionComposition.'+n for n in (
  'identityTriple','identityTriple_isFunction','identityTriple_value_iff','composeTriple',
  'composeTriple_isFunction','composeTriple_value_iff','composeTriple_graph_iff',
  'TA_PRO_00012_compose_assoc','TA_PRO_00012_compose_identity')}
 decls.update('TratadoAnalisis.Foundations.UnaryQuotient.'+n for n in (
  'quotientProjection','quotientProjection_isFunction','quotientProjection_value_iff',
  'SurjectiveTriple','TA_PRO_00015_quotientProjection_surjective','RespectsUnaryQuotient',
  'unaryQuotientRule','unaryQuotientLift','unaryQuotientLift_value_iff',
  'unaryQuotientLift_isFunction','quotient_factor_iff_values','TA_THM_00005_unary_quotient'))
 need(set(unary_quotient)==decls and all(set(a)<= {'propext','Quot.sound'} for a in unary_quotient.values()),'TA-THM-00005 axiom audit mismatch')
 print('PASS TA-THM-00005: triple composition, surjective projection and unique unary descent; zero Choice/sorryAx/own axioms',flush=True)
 function_inverse=logs(logdir/'FunctionInverseAudit-strict.log')
 decls={'TratadoAnalisis.Foundations.FunctionInverse.'+n for n in (
  'InjectiveTriple','BijectiveTriple','IsTwoSidedInverse','inverseTriple','inverseTriple_isFunction',
  'inverseTriple_value_iff','inverseTriple_graph_iff','inverseTriple_isTwoSided',
  'bijectiveTriple_of_inverse','twoSidedInverse_unique','TA_THM_00004_bijective_iff_existsUnique_inverse')}
 need(set(function_inverse)==decls and all(set(a)<= {'propext','Quot.sound'} for a in function_inverse.values()),'TA-THM-00004 axiom audit mismatch')
 print('PASS TA-THM-00004: bijection iff unique two-sided inverse of triples; zero Choice/sorryAx/own axioms',flush=True)
 function_image=logs(logdir/'FunctionImageAudit-strict.log')
 decls={'TratadoAnalisis.Foundations.FunctionImage.'+n for n in (
  'functionImage','functionPreimage','mem_functionImage_iff','mem_functionPreimage_iff',
  'functionImage_eq_graph_image','mem_functionPreimage_graph_iff','functionPreimage_union',
  'functionPreimage_inter','functionPreimage_complement','TA_PRO_00013_preimage_laws')}
 need(set(function_image)==decls and all(set(a)<= {'propext','Quot.sound'} for a in function_image.values()),'TA-PRO-00013 axiom audit mismatch')
 print('PASS TA-PRO-00013: graph image, preimage and the three preimage laws; zero Choice/sorryAx/own axioms',flush=True)
 need(len(merged)==1230 and merged==baseline(C/'AXIOMAS.txt'),'Aggregate mismatch');need(Counter(merged.values())==Counter({('Quot.sound','propext'):1150,('Classical.choice','Quot.sound','propext'):65,('Quot.sound',):6,('propext',):4,():5}),'Axiom distribution mismatch');print('PASS-RELEASE-CANDIDATE-v0.2.0: 1230/1230; 65 historical Choice; zero new Choice; zero sorryAx',flush=True)
def run(args,path):
 p=subprocess.run(['lake','env','lean',*args],cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);path.write_bytes(p.stdout)
 if p.returncode:print(p.stdout.decode('utf-8',errors='replace')[-16000:],flush=True);raise RuntimeError('Lean failed: '+str(args))
def strict_log_name(n):
 prefix='Comparison-' if n.startswith('TratadoAnalisis/Comparison/') else ''
 if n.startswith('TratadoAnalisis/Chapter12/'):prefix='Chapter12-'
 if n.startswith('TratadoAnalisis/Chapter13/'):prefix='Chapter13-'
 if n.startswith('TratadoAnalisis/Chapter14/'):prefix='Chapter14-'
 if n.startswith('TratadoAnalisis/Chapter15/'):prefix='Chapter15-'
 if n.startswith('TratadoAnalisis/Chapter16/'):prefix='Chapter16-'
 if n.startswith('TratadoAnalisis/Chapter17/'):prefix='Chapter17-'
 if n.startswith('TratadoAnalisis/Chapter18/'):prefix='Chapter18-'
 if n.startswith('TratadoAnalisis/Chapter19/'):prefix='Chapter19-'
 if n.startswith('TratadoAnalisis/Chapter20/'):prefix='Chapter20-'
 if n.startswith('TratadoAnalisis/Chapter21/'):prefix='Chapter21-'
 if n.startswith('TratadoAnalisis/Chapter22/'):prefix='Chapter22-'
 if n.startswith('TratadoAnalisis/Chapter23/'):prefix='Chapter23-'
 if n.startswith('TratadoAnalisis/Chapter24/'):prefix='Chapter24-'
 return prefix+Path(n).stem+'-strict.log'
def main():
 a=argparse.ArgumentParser();a.add_argument('--static',action='store_true');a.add_argument('--logs',type=Path);a.add_argument('--regenerate-logs',type=Path);a=a.parse_args();static()
 if a.static:return
 if a.logs:audit(a.logs);return
 if a.regenerate_logs:
  need(not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=ROOT).strip(),'Regenerated release logs require a clean tracked worktree')
  t=a.regenerate_logs;t.mkdir(parents=True,exist_ok=True)
  (t/'SOURCE_SHA.txt').write_text(subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT).decode().strip()+'\n',encoding='utf-8')
  print('Kernel audit: C10',flush=True);run(['-DwarningAsError=true','tests/CauchyCompletionAudit.lean'],t/'C10.log')
  print('Kernel audit: C09',flush=True);run(['-DwarningAsError=true','tests/CauchySupremumAudit.lean'],t/'C09.log')
  for n in STRICT+CURRENT_STRICT:print('Strict: '+n,flush=True);run(['-DwarningAsError=true',n],t/strict_log_name(n))
  for k,probe,ref,n in GROUPS:print('Kernel audit: '+k,flush=True);run([probe],t/(k+'.log'))
  audit(t);static()
  need((t/'SOURCE_SHA.txt').read_text().strip()==subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT).decode().strip(),'Source SHA changed during release verification')
  need(not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=ROOT).strip(),'Tracked worktree changed during release verification');return
 with tempfile.TemporaryDirectory(prefix='ta-c08-ci-') as td:
  t=Path(td)
  print('Kernel audit: C10',flush=True);run(['-DwarningAsError=true','tests/CauchyCompletionAudit.lean'],t/'C10.log')
  print('Kernel audit: C09',flush=True);run(['-DwarningAsError=true','tests/CauchySupremumAudit.lean'],t/'C09.log')
  for n in STRICT+CURRENT_STRICT:print('Strict: '+n,flush=True);run(['-DwarningAsError=true',n],t/strict_log_name(n))
  for k,probe,ref,n in GROUPS:print('Kernel audit: '+k,flush=True);run([probe],t/(k+'.log'))
  audit(t)
 static()
if __name__=='__main__':main()
