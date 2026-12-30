# Capítulo 23 · Sucesiones y series de funciones

Las 41 entradas numeradas de §§23.1–7 corresponden a los archivos `_tratado-cap23-01.md` a `_tratado-cap23-07.md` del [manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos). La [interfaz](../TratadoAnalisis/Chapter23/FunctionSeries.lean) reúne doce módulos en `TratadoAnalisis.Chapter23`.

```lean
import TratadoAnalisis.Chapter23.FunctionSeries

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter16
open TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter23

example {F : OrderedFieldData} {D : Set (El F)} {s : FunSeq D} {f : RFun D}
    (h : UniformLimit (partialSums s) f) (k : ∀ n, Cont (s n)) : Cont f :=
  h.cont (partial_cont k)
```

## Hipótesis y construcciones

En un dominio fijo, incluso vacío, `familyTriple` codifica la sucesión como una función de ω en el espacio de funciones del dominio al cuerpo. La evaluación en un punto recupera una sucesión numérica. El parámetro `em` explicita el tercero excluido y `C` la completitud. El criterio de Cauchy construye la función límite evaluando el límite único del capítulo 13 en cada argumento. Los umbrales uniformes preceden al argumento, también cuando el dominio es ilimitado. Las pruebas prescinden de la elección numerable.

La discontinuidad del límite de las potencias en 1 refuta la uniformidad mediante §23.3. Las sumas telescópicas recuperan esas mismas potencias. Los picos armónicos de §23.7.7 se calculan sobre los numerales del cuerpo. La fórmula para la suma parcial da convergencia absoluta uniforme aunque cualquier mayorante numérico tendría que dominar a la serie armónica.

En §23.4 se comparan las sumas extremas en una misma partición y se transportan cotas en rectángulos de Darboux. Ambas estimaciones usan la longitud total. El segundo argumento cubre también los intervalos degenerados. Las integrales acumuladas se formulan por sus valores sobre cada segmento inicial. Los triángulos de área uno se escriben con la parte positiva y el valor absoluto. Sus dos mitades se integran por Newton–Leibniz.

En §23.5 la cota de las derivadas se aplica a las diferencias de funciones. El anclaje fija la constante. El cociente del último ejemplo se acota por el recíproco del numeral positivo, una cota suficiente para la convergencia uniforme. Su derivada en cero vale uno en cada índice, mientras que la derivada del límite constante vale cero.

## Correspondencia por entrada

| Entrada | Declaraciones |
|---|---|
| 23.1.1 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `FunSeq`<br>[Graphs](../TratadoAnalisis/Chapter23/Graphs.lean) · `familyTriple`, `family_mem`, `family_term` |
| 23.1.2 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `atPoint`<br>[Graphs](../TratadoAnalisis/Chapter23/Graphs.lean) · `evaluation_unique` |
| 23.1.3 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `Pointwise`<br>[Graphs](../TratadoAnalisis/Chapter23/Graphs.lean) · `pointwise_graph` |
| 23.1.4 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `Pointwise.unique`<br>[Graphs](../TratadoAnalisis/Chapter23/Graphs.lean) · `limit_triple_unique` |
| 23.1.5 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `UniformLimit`, `uniform_empty`, `UniformLimit.restrict` |
| 23.1.6 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `UniformLimit.pointwise` |
| 23.1.7 | [Examples](../TratadoAnalisis/Chapter23/Examples.lean) · `power_pointwise`, `step_discontinuous`, `power_not_uniform` |
| 23.2.1 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `UniformCauchy`, `UniformCauchy.atPoint` |
| 23.2.2 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `UniformLimit.cauchy` |
| 23.2.3 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `pointwise_iff`, `UniformCauchy.pointwise_limit` |
| 23.2.4 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `UniformCauchy.of_pointwise`, `uniform_cauchy`, `UniformLimit.unique` |
| 23.2.5 | [Core](../TratadoAnalisis/Chapter23/Core.lean) · `UniformCauchy.restrict`, `cauchy_union` |
| 23.3.1 | [Continuity](../TratadoAnalisis/Chapter23/Continuity.lean) · `three_errors`, `UniformLimit.contAt` |
| 23.3.2 | [Continuity](../TratadoAnalisis/Chapter23/Continuity.lean) · `UniformLimit.cont` |
| 23.3.3 | [Continuity](../TratadoAnalisis/Chapter23/Continuity.lean) · `local_uniform_contAt` |
| 23.3.4 | [Continuity](../TratadoAnalisis/Chapter23/Continuity.lean) · `UniformLimit.uniform` |
| 23.4.1 | [Integration](../TratadoAnalisis/Chapter23/Integration.lean) · `perturb_bounded`, `perturb_bracket`, `perturb_gap`<br>[Darboux](../TratadoAnalisis/Chapter23/Darboux.lean) · `darboux_delta`, `darboux_perturbation` |
| 23.4.2 | [Integration](../TratadoAnalisis/Chapter23/Integration.lean) · `length_scale`, `UniformLimit.integrable` |
| 23.4.3 | [Integration](../TratadoAnalisis/Chapter23/Integration.lean) · `integral_error`, `integral_limit`, `integral_interchange` |
| 23.4.4 | [Integration](../TratadoAnalisis/Chapter23/Integration.lean) · `accumulated_uniform` |
| 23.4.5 | [Triangles](../TratadoAnalisis/Chapter23/Triangles.lean) · `tent`, `tent_cont`, `tent_left`, `tent_right`, `tent_zero`, `tentSeq`, `tentSeq_pointwise`, `tent_area`, `tentSeq_integral`, `integral_counterexample` |
| 23.5.1 | [Differentiation](../TratadoAnalisis/Chapter23/Differentiation.lean) · `DerivativeSeq` |
| 23.5.2 | [Differentiation](../TratadoAnalisis/Chapter23/Differentiation.lean) · `increment_control` |
| 23.5.3 | [Differentiation](../TratadoAnalisis/Chapter23/Differentiation.lean) · `anchored_limit` |
| 23.5.4 | [Differentiation](../TratadoAnalisis/Chapter23/Differentiation.lean) · `limit_increment`, `slope_control`, `differentiate_limit` |
| 23.5.5 | [DerivativeExamples](../TratadoAnalisis/Chapter23/DerivativeExamples.lean) · `drifting`, `no_anchor` |
| 23.5.6 | [DerivativeExamples](../TratadoAnalisis/Chapter23/DerivativeExamples.lean) · `flatten`, `flatten_cont`, `flatten_bound`, `flatten_uniform`, `flatten_differentiable`, `flatten_derivative_seq`, `derivative_origin`, `derivatives_not_uniform` |
| 23.6.1 | [Series](../TratadoAnalisis/Chapter23/Series.lean) · `partialSums`, `partial_zero`, `partial_step`, `partial_unique` |
| 23.6.2 | [Series](../TratadoAnalisis/Chapter23/Series.lean) · `PointwiseSummable`, `UniformSummable`, `pointwise_series`, `seriesSum`, `seriesSum_spec`, `UniformSummable.sum_limit` |
| 23.6.3 | [Series](../TratadoAnalisis/Chapter23/Series.lean) · `functionBlock`, `block_value`, `block_single`, `partial_join` |
| 23.6.4 | [Series](../TratadoAnalisis/Chapter23/Series.lean) · `UniformBlocks`, `UniformSummable.blocks`, `uniform_series_cauchy`<br>[FunctionSeries](../TratadoAnalisis/Chapter23/FunctionSeries.lean) · `unique_uniform_sum` |
| 23.6.5 | [Series](../TratadoAnalisis/Chapter23/Series.lean) · `UniformSummable.terms` |
| 23.6.6 | [Examples](../TratadoAnalisis/Chapter23/Examples.lean) · `harmonicConstants`, `harmonic_example` |
| 23.6.7 | [Examples](../TratadoAnalisis/Chapter23/Examples.lean) · `differences`, `telescope`, `power_series_example` |
| 23.7.1 | [Series](../TratadoAnalisis/Chapter23/Series.lean) · `magnitudes`<br>[Majorant](../TratadoAnalisis/Chapter23/Majorant.lean) · `PointwiseAbsolute`, `UniformAbsolute` |
| 23.7.2 | [Majorant](../TratadoAnalisis/Chapter23/Majorant.lean) · `block_absolute`, `block_majorant` |
| 23.7.3 | [Majorant](../TratadoAnalisis/Chapter23/Majorant.lean) · `PointwiseAbsolute.summable`, `UniformAbsolute.summable` |
| 23.7.4 | [Majorant](../TratadoAnalisis/Chapter23/Majorant.lean) · `weierstrass_test`, `series_remainder`, `majorant_remainder` |
| 23.7.5 | [Series](../TratadoAnalisis/Chapter23/Series.lean) · `partial_cont`<br>[Majorant](../TratadoAnalisis/Chapter23/Majorant.lean) · `dominated_cont` |
| 23.7.6 | [Integration](../TratadoAnalisis/Chapter23/Integration.lean) · `integrate_partial`, `dominated_integral` |
| 23.7.7 | [Examples](../TratadoAnalisis/Chapter23/Examples.lean) · `harmonicPeaks`, `peaks_partial`, `m_not_necessary` |
