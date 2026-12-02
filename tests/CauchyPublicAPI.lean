import TratadoAnalisis.Cauchy

/-! Enunciados de incompletitud desde la interfaz pública de Cauchy. -/

universe u

open TratadoAnalisis.Cauchy.Bisection
open TratadoAnalisis.Cauchy.CauchySequences
open TratadoAnalisis.Cauchy.RationalConvergence
open TratadoAnalisis.Cauchy.SequentialIncompleteness
open TratadoAnalisis.Rationals.Construction

example : (lowerBisection : ZFSet.{u}) ∈ cauchySequences ∧
    ∀ l : ZFSet.{u}, l ∈ rationalsTA → ¬ RationalConverges lowerBisection l :=
  TA_THM_00061_bisection_cauchy_no_limit

example : ¬ RationalSequentialComplete.{u} :=
  TA_COR_00029_rational_not_sequentially_complete
