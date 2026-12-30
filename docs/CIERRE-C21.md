# Capítulo 21 · Integral de Riemann–Darboux

La [interfaz](../TratadoAnalisis/Chapter21/Riemann.lean) reúne las declaraciones de `TratadoAnalisis.Chapter21`. La tabla recorre las 58 entradas de §§21.1–9 en los archivos `_tratado-cap21-01.md` a `_tratado-cap21-09.md` del [manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos).

```lean
import TratadoAnalisis.Chapter21.Riemann

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter15
open TratadoAnalisis.Chapter16 TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter21

example {F : OrderedFieldData} {a b : El F} {f : RFun (closedSegment a b)}
    (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a ≤ b) (hf : Cont f) :
    Integrable f a b := integrable_cont em C hab (Set.Subset.refl _) hf
```

## Representación de las particiones y de las sumas

Cada hoja de `Partition a b` lleva la prueba de que sus extremos están estrictamente ordenados. La concatenación exige que los extremos comunes coincidan. Su recorrido produce una lista estricta de longitud igual al número de celdas más uno. Dos árboles con las mismas particiones pueden diferir en la parentización. Se demuestra la igualdad de las listas, y la monotonía de las sumas en ambos sentidos implica la igualdad de sus valores.

Los predicados `Darboux` y `Tagged` registran las sumas posibles sobre un árbol. Las etiquetas llevan las pruebas de pertenencia a las celdas. La aproximación de ambos extremos utiliza inducción finita con la mitad de la tolerancia en cada rama. No hace falta un selector simultáneo de etiquetas para todas las particiones.

Para el cálculo se admiten también encierros `Bracket` formados con cotas locales cualesquiera y celdas de ancho cero. Esto permite cortar exactamente un encierro en cualquier punto. Si los extremos son distintos, `Bracket.optimal` elimina las celdas nulas y da una partición estricta con sumas óptimas al menos tan precisas. Por `strict_extrema`, los conjuntos de cotas determinantes del supremo y del ínfimo son los mismos. Las familias auxiliares de sumas pueden contener valores adicionales.

`HasIntegral f a b L` exige el orden de los extremos, la inclusión en el dominio de `f`, la acotación y encierros de `L` de brecha arbitrariamente pequeña. `hasIntegral_iff` prueba que el valor es a la vez el supremo inferior y el ínfimo superior. La función `integral` recupera el valor por unicidad en el portador. El singleton se trata por separado, sin producir una partición estricta degenerada. Se conserva el dominio de partida al integrar en subintervalos.

El control de malla se obtiene cortando la partición variable en cada unión de la partición fija. Cada corte afecta como máximo a una celda. El argumento da primero una cota con el número de cortes interiores y después la del manuscrito con el número de celdas. `tagged_iff` exige extremos distintos. La equivalencia identifica el valor obtenido con todas las sumas suficientemente finas.

## Alcance del cotejo

[PartitionCodes](../TratadoAnalisis/Chapter21/PartitionCodes.lean) asocia a cada partición de n celdas el par de n y el triple de nodos de dominio ordinal n+1 y codominio [a,b]. La igualdad de esos pares equivale a la igualdad de los conjuntos de nodos. A la inversa, de toda lista estricta con extremos a y b se obtiene un árbol con ese recorrido. El conjunto de pares se define por separación dentro de un ambiente común.

Las etiquetas se recorren en el mismo orden que las celdas. Su triple tiene dominio ordinal n y conserva el intervalo como codominio. Para cualquier función definida en todo el intervalo, cada triple admisible determina una suma única. `tagged_graph` recupera la formulación existencial usada en las estimaciones. Los extremos locales se desarrollan sobre celdas cerradas. El tercero excluido `em` y la completitud `C` son parámetros explícitos donde se requieren.

## §21.1 · Particiones y refinamientos

| Entrada | Módulo y declaraciones |
|---|---|
| 21.1.1 | [Partitions](../TratadoAnalisis/Chapter21/Partitions.lean) · `Partition`<br>[Nodes](../TratadoAnalisis/Chapter21/Nodes.lean) · `Partition.nodes`, `Partition.nodes_strict`, `Partition.nodes_length`<br>`Partition.code`, `Partition.typed`, `Partition.code_eq_iff`, `partitionSet_iff` |
| 21.1.2 | [Partitions](../TratadoAnalisis/Chapter21/Partitions.lean) · `Partition.leaf`, `Partition.lt`, `Partition.widths`, `partitions_iff`, `Partition.cover`, `Cell.interior_unique` |
| 21.1.3 | [Refinement](../TratadoAnalisis/Chapter21/Refinement.lean) · `Refines`, `Partition.Node` |
| 21.1.4 | [Refinement](../TratadoAnalisis/Chapter21/Refinement.lean) · `Partition.cut`, `Cut.nodes` |
| 21.1.5 | [Refinement](../TratadoAnalisis/Chapter21/Refinement.lean) · `common_refinement` |

## §21.2 · Cotas locales y sumas

| Entrada | Módulo y declaraciones |
|---|---|
| 21.2.1 | [Core](../TratadoAnalisis/Chapter21/Core.lean) · `Controls`, `BoundedOn` |
| 21.2.2 | [Exact](../TratadoAnalisis/Chapter21/Exact.lean) · `local_extrema`, `LocalExtrema.mono` |
| 21.2.3 | [Exact](../TratadoAnalisis/Chapter21/Exact.lean) · `LocalExtrema`<br>[ExactAlgebra](../TratadoAnalisis/Chapter21/ExactAlgebra.lean) · `OscillationSum` |
| 21.2.4 | [Exact](../TratadoAnalisis/Chapter21/Exact.lean) · `Darboux`, `darboux_exists`, `Darboux.unique` |
| 21.2.5 | [Exact](../TratadoAnalisis/Chapter21/Exact.lean) · `Darboux.global`<br>[ExactAlgebra](../TratadoAnalisis/Chapter21/ExactAlgebra.lean) · `Darboux.oscillation_sum` |
| 21.2.6 | [Refinement](../TratadoAnalisis/Chapter21/Refinement.lean) · `Cut.nodes`<br>[Comparison](../TratadoAnalisis/Chapter21/Comparison.lean) · `Darboux.refine` |
| 21.2.7 | [Nodes](../TratadoAnalisis/Chapter21/Nodes.lean) · `strict_list_unique`, `Partition.nodes_unique` |
| 21.2.8 | [Comparison](../TratadoAnalisis/Chapter21/Comparison.lean) · `Darboux.refine` |
| 21.2.9 | [Core](../TratadoAnalisis/Chapter21/Core.lean) · `Bracket.cross`<br>[Exact](../TratadoAnalisis/Chapter21/Exact.lean) · `Darboux.bracket` |

## §21.3 · Integrales extremas

| Entrada | Módulo y declaraciones |
|---|---|
| 21.3.1 | [Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `lowerSums`, `upperSums`<br>[Criterion](../TratadoAnalisis/Chapter21/Criterion.lean) · `strict_extrema` |
| 21.3.2 | [Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `darboux_extrema`<br>[Exact](../TratadoAnalisis/Chapter21/Exact.lean) · `darboux_exists`, `Darboux.global` |
| 21.3.3 | [Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `LowerIntegral`, `UpperIntegral` |
| 21.3.4 | [Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `darboux_bounds` |
| 21.3.5 | [Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `Bracket.tighten`, `darboux_approx`<br>[Mesh](../TratadoAnalisis/Chapter21/Mesh.lean) · `Bracket.optimal` |

## §21.4 · Criterio e integral

| Entrada | Módulo y declaraciones |
|---|---|
| 21.4.1 | [Core](../TratadoAnalisis/Chapter21/Core.lean) · `Integrable`, `HasIntegral`<br>[Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `hasIntegral_iff` |
| 21.4.2 | [Criterion](../TratadoAnalisis/Chapter21/Criterion.lean) · `StrictGap`, `darboux_criterion`, `Darboux.persist` |
| 21.4.3 | [Intervals](../TratadoAnalisis/Chapter21/Intervals.lean) · `integral`, `integral_rule`, `integral_spec` |
| 21.4.4 | [Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `HasIntegral.trap`<br>[Criterion](../TratadoAnalisis/Chapter21/Criterion.lean) · `integral_error` |
| 21.4.5 | [Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `HasIntegral.determine`, `HasIntegral.unique` |
| 21.4.6 | [Examples](../TratadoAnalisis/Chapter21/Examples.lean) · `dirichlet`, `dirichlet_bounds`, `dirichlet_gap`, `dirichlet_not_integrable` |

## §21.5 · Operaciones y orden

| Entrada | Módulo y declaraciones |
|---|---|
| 21.5.1 | [Algebra](../TratadoAnalisis/Chapter21/Algebra.lean) · `exact_constant`, `integral_constant`, `HasIntegral.add`, `HasIntegral.scale`<br>[ExactAlgebra](../TratadoAnalisis/Chapter21/ExactAlgebra.lean) · `darboux_constant` |
| 21.5.2 | [Exact](../TratadoAnalisis/Chapter21/Exact.lean) · `Darboux.mono`<br>[Algebra](../TratadoAnalisis/Chapter21/Algebra.lean) · `HasIntegral.mono` |
| 21.5.3 | [ExactAlgebra](../TratadoAnalisis/Chapter21/ExactAlgebra.lean) · `LocalExtrema.add`, `Darboux.add` |
| 21.5.4 | [Core](../TratadoAnalisis/Chapter21/Core.lean) · `Bracket.add`<br>[Algebra](../TratadoAnalisis/Chapter21/Algebra.lean) · `HasIntegral.add` |
| 21.5.5 | [ExactAlgebra](../TratadoAnalisis/Chapter21/ExactAlgebra.lean) · `LocalExtrema.scale_pos`, `LocalExtrema.neg`, `Darboux.scale_pos`, `Darboux.scale_neg`, `darboux_constant` |
| 21.5.6 | [Algebra](../TratadoAnalisis/Chapter21/Algebra.lean) · `HasIntegral.scale_nn`, `HasIntegral.scale` |
| 21.5.7 | [Algebra](../TratadoAnalisis/Chapter21/Algebra.lean) · `HasIntegral.linear`, `HasIntegral.sub` |
| 21.5.8 | [Algebra](../TratadoAnalisis/Chapter21/Algebra.lean) · `HasIntegral.nonneg`<br>[Darboux](../TratadoAnalisis/Chapter21/Darboux.lean) · `HasIntegral.bounds` |

## §21.6 · Cortes y aditividad

| Entrada | Módulo y declaraciones |
|---|---|
| 21.6.1 | [Refinement](../TratadoAnalisis/Chapter21/Refinement.lean) · `Cut`, `Partition.cut`, `Cut.nodes`<br>[Partitions](../TratadoAnalisis/Chapter21/Partitions.lean) · `Partition.join` |
| 21.6.2 | [Comparison](../TratadoAnalisis/Chapter21/Comparison.lean) · `Cut.exact`<br>[Core](../TratadoAnalisis/Chapter21/Core.lean) · `Bracket.cut` |
| 21.6.3 | [Intervals](../TratadoAnalisis/Chapter21/Intervals.lean) · `Gap.cut`, `integrable_split`, `Integrable.subsegment`, `HasIntegral.restrict` |
| 21.6.4 | [Intervals](../TratadoAnalisis/Chapter21/Intervals.lean) · `HasIntegral.join`, `HasIntegral.split` |
| 21.6.5 | [Intervals](../TratadoAnalisis/Chapter21/Intervals.lean) · `integral_singleton` |
| 21.6.6 | [Intervals](../TratadoAnalisis/Chapter21/Intervals.lean) · `HasIntegral.join`, `HasIntegral.split` |
| 21.6.7 | [Partitions](../TratadoAnalisis/Chapter21/Partitions.lean) · `Partition.integral_sum` |

## §21.7 · Integrabilidad por continuidad

| Entrada | Módulo y declaraciones |
|---|---|
| 21.7.1 | [Partitions](../TratadoAnalisis/Chapter21/Partitions.lean) · `equal_width`, `fine_partition` |
| 21.7.2 | [Continuity](../TratadoAnalisis/Chapter21/Continuity.lean) · `LocalExtrema.oscillation`, `cell_distance`, `Darboux.oscillation` |
| 21.7.3 | [Continuity](../TratadoAnalisis/Chapter21/Continuity.lean) · `uniform_gap`, `integrable_uniform` |
| 21.7.4 | [Continuity](../TratadoAnalisis/Chapter21/Continuity.lean) · `integrable_cont` |
| 21.7.5 | [Continuity](../TratadoAnalisis/Chapter21/Continuity.lean) · `integrable_polynomial`, `integrable_rational` |

## §21.8 · Monotonía

| Entrada | Módulo y declaraciones |
|---|---|
| 21.8.1 | [Monotone](../TratadoAnalisis/Chapter21/Monotone.lean) · `Increasing.extrema`, `Decreasing.extrema` |
| 21.8.2 | [Monotone](../TratadoAnalisis/Chapter21/Monotone.lean) · `Increasing.telescoping`<br>[Variation](../TratadoAnalisis/Chapter21/Variation.lean) · `monotone_variation`, `Variation.bound`, `Variation.equal_width` |
| 21.8.3 | [Monotone](../TratadoAnalisis/Chapter21/Monotone.lean) · `integrable_increasing`, `integrable_decreasing` |
| 21.8.4 | [Examples](../TratadoAnalisis/Chapter21/Examples.lean) · `stepFun`, `step_bounds`, `step_increasing`, `step_discontinuous` |
| 21.8.5 | [Examples](../TratadoAnalisis/Chapter21/Examples.lean) · `step_integral_left`, `step_integral` |

## §21.9 · Etiquetas y malla

| Entrada | Módulo y declaraciones |
|---|---|
| 21.9.1 | [Tagged](../TratadoAnalisis/Chapter21/Tagged.lean) · `Tagged`, `Labelled`, `tagSet`, `tagSet_nonempty`, `TaggedValue`, `tag_value`, `tagged_graph` |
| 21.9.2 | [Tagged](../TratadoAnalisis/Chapter21/Tagged.lean) · `tagged_exists`, `Tagged.trap` |
| 21.9.3 | [Tagged](../TratadoAnalisis/Chapter21/Tagged.lean) · `Darboux.tag_approx` |
| 21.9.4 | [Partitions](../TratadoAnalisis/Chapter21/Partitions.lean) · `Partition.mesh`, `Mesh.unique`, `fine_partition` |
| 21.9.5 | [Partitions](../TratadoAnalisis/Chapter21/Partitions.lean) · `Mesh`, `Mesh.fine_iff`, `Fine` |
| 21.9.6 | [Comparison](../TratadoAnalisis/Chapter21/Comparison.lean) · `Cut.gap`<br>[Mesh](../TratadoAnalisis/Chapter21/Mesh.lean) · `mesh_inherit`, `gap_by_mesh`, `HasIntegral.fine_gap` |
| 21.9.7 | [Tagged](../TratadoAnalisis/Chapter21/Tagged.lean) · `TagLimit` |
| 21.9.8 | [Tagged](../TratadoAnalisis/Chapter21/Tagged.lean) · `HasIntegral.tag_limit`, `TagLimit.unique`, `tagged_iff` |
