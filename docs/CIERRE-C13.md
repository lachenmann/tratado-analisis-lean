# Capítulo 13 · Sucesiones reales

La [edición publicada](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-13-sucesiones-reales.html) abre la Parte II con **76 entradas numeradas** en §§13.1–13.12. Hay 18 definiciones, 29 proposiciones, 14 teoremas, 8 corolarios, 5 lemas y 2 notaciones. Se conserva la numeración de los [archivos de la edición cotejada](https://github.com/lachenmann/matematica-abierta/tree/60b09772b9ddba2b191f99a44b8381ad039bb0e8/libros/capitulos), desde `_tratado-cap13-00.md` hasta `_tratado-cap13-12.md`. La introducción §13.0 fija la interpretación estructural de ℝ.

La formalización demuestra el criterio de Cauchy para sucesiones reales, la existencia de subsucesiones convergentes de toda sucesión acotada y la caracterización de la convergencia mediante los límites extremos. Las tres afirmaciones se pueden aplicar directamente a triples de ω en el cuerpo mediante la [interfaz de sucesiones reales](../TratadoAnalisis/Chapter13/RealSequences.lean).

```lean
import TratadoAnalisis.Chapter13.RealSequences

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
#check cauchy_criterion
#check bolzano_triple
#check graph_singleton_iff
#check limitPoints_extrema
```

## Representación e hipótesis

El [capítulo 12](CIERRE-C12.md) permite trabajar sobre un cuerpo ordenado completo arbitrario. En este capítulo, `F : OrderedFieldData` conserva el portador de tipo `ZFSet`, las operaciones relacionales, el orden y las leyes del cuerpo. `El F` añade a cada elemento su prueba de pertenencia. Las demostraciones de álgebra de límites se aplican a cuerpos ordenados. La hipótesis `C : Complete F` se pide cuando se usan la completitud o una consecuencia suya.

Las dos presentaciones de una sucesión se relacionan por igualdades demostradas. `sequences F` es el espacio funcional del capítulo 0 sobre `omegaTA` y `F.S`. Para las pruebas término a término se usa `RealSeq F`, una familia de elementos indexada por códigos naturales. Cada miembro de ω admite un único código por `exists_natEncode_eq_of_mem` y `natEncode_injective`. Los lemas `evaluate_graph` y `graph_evaluate` justifican ambos cambios de presentación. El orden de los índices se traduce con `NatLETA_natEncode_iff`.

La notación `a ⟶ᵣ x` expresa convergencia a x. La expresión `limit em h` requiere una prueba `h : Converges a`. En cambio, hablar de una sucesión de Cauchy no presupone un candidato a límite. Los límites extremos requieren una prueba de acotación y pertenecen al cuerpo.

## §§13.1–13.2 · Funciones, colas y eventualidad

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 13.1.1 | [Sequences](../TratadoAnalisis/Chapter13/Sequences.lean) · `sequences`, `RealSeq`, `graph`, `graph_mem`, `term`, `evaluate_graph`, `graph_evaluate` | Cada sucesión se representa por un triple de ω en F. Evaluar y volver a formar el grafo son operaciones inversas. |
| Proposición 13.1.2 | [Sequences](../TratadoAnalisis/Chapter13/Sequences.lean) · `sequence_eq_iff`, `graph_injective` | Dos triples son iguales si y solo si coinciden sus términos en cada natural. |
| Definición 13.1.3 | [Sequences](../TratadoAnalisis/Chapter13/Sequences.lean) · `binary_function`, `binary_value`, `unary_function`, `unary_value`, `pointwise` | Las operaciones son funciones del espacio de sucesiones o de su cuadrado. Se verifica la evaluación de la suma, el opuesto, el producto y la resta. |
| Definición 13.1.4 | [Sequences](../TratadoAnalisis/Chapter13/Sequences.lean) · `constant`, `constants_function`, `constants_value` | La aplicación que asigna a cada elemento su sucesión constante es un triple funcional. |
| Proposición 13.1.5 | [Sequences](../TratadoAnalisis/Chapter13/Sequences.lean) · `constant_operations` | Las constantes preservan las cuatro operaciones puntuales. |
| Definición 13.2.1 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `segment`, `mem_segment`, `segment_self` | El segmento final se define por separación en ω con el orden natural y contiene su umbral. |
| Proposición 13.2.2 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `segment_mono` | Aumentar el umbral reduce el segmento final. |
| Definición 13.2.3 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `tail` | El término k de la cola reindexada desde N es el término N + k de la sucesión original. |
| Definición 13.2.4 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `EventualSet`, `Eventual`, `indices`, `eventualSet_iff`, `eventual_indices` | Un conjunto eventual contiene un segmento final. La condición sobre predicados equivale a la condición sobre sus conjuntos de índices. |
| Proposición 13.2.5 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `eventual_univ`, `EventualSet.mono`, `EventualSet.inter`, `Eventual.mono`, `Eventual.and` | La eventualidad vale en ω y se conserva por ampliación e intersección. Para predicados se obtienen implicación y conjunción. |
| Definición 13.2.6 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `Agree`, `agreement`, `mem_agreement` | La coincidencia eventual se separa dentro del cuadrado del espacio de sucesiones. |
| Proposición 13.2.7 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `Agree.refl`, `Agree.symm`, `Agree.trans`, `agreement_equivalence` | Se verifica la relación de equivalencia conjuntista del capítulo 0. |
| Proposición 13.2.8 | [Eventually](../TratadoAnalisis/Chapter13/Eventually.lean) · `agree_iff_tail` | La coincidencia eventual equivale a la igualdad de colas reindexadas a partir de un mismo umbral. |

## §§13.3–13.4 · Convergencia y acotación

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 13.3.1 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `Tends`, `Converges` <br> [Estimates](../TratadoAnalisis/Chapter13/Estimates.lean) · `mag_spec` <br> [RealSequences](../TratadoAnalisis/Chapter13/RealSequences.lean) · `GraphTends`, `graph_tends_iff` | La convergencia a x significa que para cada ε positivo, el error absoluto es eventualmente menor que ε. Se prueba la traducción de los cuantificadores en ω. |
| Notación 13.3.2 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `Tends` | La notación local de Lean para la convergencia es `a ⟶ᵣ x`. |
| Proposición 13.3.3 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `tends_sets`, `tends_between`, `tends_intervals` <br> [Estimates](../TratadoAnalisis/Chapter13/Estimates.lean) · `error_lt` | La definición equivale a la eventualidad del conjunto de índices, a las desigualdades estrictas y a la pertenencia eventual al intervalo abierto centrado. |
| Proposición 13.3.4 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `tends_constant` | La sucesión constante converge a su valor. |
| Teorema 13.3.5 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `limit_unique`, `limit_existsUnique` | Una sucesión convergente tiene un único límite. |
| Notación 13.3.6 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `limit`, `tends_limit`, `limit_eq_iff` | La notación de límite requiere la prueba de convergencia. Su valor es x si y solo si la sucesión converge a x. |
| Proposición 13.3.7 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `Agree.tends_iff`, `Agree.converges_iff`, `limit_congr` | La coincidencia eventual conserva la convergencia y el valor del límite. |
| Definición 13.4.1 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `UpperBounded`, `LowerBounded`, `Bounded` <br> [Extrema](../TratadoAnalisis/Chapter13/Extrema.lean) · `upperBounded_iff`, `lowerBounded_iff` <br> [RealSequences](../TratadoAnalisis/Chapter13/RealSequences.lean) · `graph_bounded_iff` | Las cotas término a término equivalen a las cotas de la imagen del triple sobre ω. |
| Proposición 13.4.2 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `bounded_iff` | La acotación bilateral equivale a una cota no negativa para todos los valores absolutos. |
| Proposición 13.4.3 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `prefix_bound` | Una inducción da una cota de cada prefijo, incluido el vacío. |
| Proposición 13.4.4 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `bounded_of_eventual` | Una cota eventual del valor absoluto se combina con una cota del prefijo restante. |
| Teorema 13.4.5 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `bounded_near`, `Tends.bounded` | Toda sucesión convergente es acotada. Basta aplicar la estimación de error con precisión uno. |

## §§13.5–13.6 · Álgebra y orden de los límites

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Proposición 13.5.1 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `Tends.add` | La suma converge a la suma de los límites. |
| Proposición 13.5.2 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `Tends.neg`, `Tends.sub` | El opuesto y la diferencia preservan los límites correspondientes. |
| Teorema 13.5.3 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `product_error`, `Tends.mul` | El error del producto se descompone en dos sumandos. A cada cota no negativa se le suma uno antes de dividir. |
| Corolario 13.5.4 | [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `Tends.const_mul` | La multiplicación por una constante conserva la convergencia. |
| Proposición 13.5.5 | [Estimates](../TratadoAnalisis/Chapter13/Estimates.lean) · `reverse_triangle` <br> [Arithmetic](../TratadoAnalisis/Chapter13/Arithmetic.lean) · `Tends.absolute` | La desigualdad triangular inversa controla el error del valor absoluto. |
| Proposición 13.6.1 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `between_el`, `Tends.separate` | Un elemento intermedio separa eventualmente las sucesiones con límites estrictamente ordenados. |
| Teorema 13.6.2 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `limit_order` | Una desigualdad amplia eventual pasa a los límites. |
| Proposición 13.6.3 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `Tends.above`, `Tends.below` | Las dos afirmaciones sobre el signo se obtienen tomando cero como cota estricta. |
| Corolario 13.6.4 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `Tends.nonzero` | Un límite distinto de cero excluye los ceros de la sucesión a partir de cierto índice. |
| Teorema 13.6.5 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `squeeze` | Si los dos extremos convergen al mismo valor, toda sucesión eventualmente intermedia tiene ese límite. |
| Corolario 13.6.6 | [Limits](../TratadoAnalisis/Chapter13/Limits.lean) · `squeeze_mag` | La dominación eventual en valor absoluto por una sucesión que tiende a cero implica límite cero. |

## §§13.7–13.8 · Convergencia monótona y criterio de Cauchy

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 13.7.1 | [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `Rising`, `Falling`, `MonotoneSeq`, `constant_monotone` | Las dos direcciones admiten igualdad. Toda constante cumple ambas. |
| Proposición 13.7.2 | [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `Rising.bounded`, `Falling.bounded` | Para una sucesión creciente basta una cota superior. Para una decreciente basta una cota inferior. |
| Teorema 13.7.3 | [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `rising_limit`, `falling_limit` <br> [Extrema](../TratadoAnalisis/Chapter13/Extrema.lean) · `range_eq`, `upper_spec`, `lower_spec` | La creciente converge al supremo del recorrido y la decreciente al ínfimo, dadas las respectivas cotas. |
| Corolario 13.7.4 | [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `monotone_iff` | Una sucesión monótona converge si y solo si es acotada. |
| Definición 13.8.1 | [CauchyCriterion](../TratadoAnalisis/Chapter13/CauchyCriterion.lean) · `IsCauchy` <br> [RealSequences](../TratadoAnalisis/Chapter13/RealSequences.lean) · `GraphCauchy`, `graph_cauchy_iff` | Para toda precisión positiva un solo umbral controla la diferencia de cualesquiera dos términos posteriores. |
| Teorema 13.8.2 | [CauchyCriterion](../TratadoAnalisis/Chapter13/CauchyCriterion.lean) · `Tends.cauchy` | La desigualdad triangular con el límite común da la condición de Cauchy. |
| Teorema 13.8.3 | [CauchyCriterion](../TratadoAnalisis/Chapter13/CauchyCriterion.lean) · `IsCauchy.bounded` | Se fija un término tardío como centro y se extiende la cota de la cola a toda la sucesión. |
| Definición 13.8.4 | [Extrema](../TratadoAnalisis/Chapter13/Extrema.lean) · `tailSet`, `mem_tailSet`, `tailSet_nonempty`, `lower`, `upper`, `lower_spec`, `upper_spec` | Las envolventes son las sucesiones de ínfimos y supremos de las imágenes de los segmentos finales. |
| Proposición 13.8.5 | [Extrema](../TratadoAnalisis/Chapter13/Extrema.lean) · `tailSet_mono` <br> [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `rising_lower`, `falling_upper`, `enclose`, `bounds_envelopes`, `lower_bounded`, `upper_bounded` | Las colas se encajan. La envolvente inferior crece, la superior decrece y encuadran cada término bajo las cotas globales. |
| Lema 13.8.6 | [CauchyCriterion](../TratadoAnalisis/Chapter13/CauchyCriterion.lean) · `width_zero` | En una sucesión de Cauchy la diferencia entre ambas envolventes converge a cero. |
| Teorema 13.8.7 | [CauchyCriterion](../TratadoAnalisis/Chapter13/CauchyCriterion.lean) · `cauchy_limit` | Los límites de las envolventes coinciden. El sándwich da la convergencia de la sucesión a ese valor. |
| Corolario 13.8.8 | [CauchyCriterion](../TratadoAnalisis/Chapter13/CauchyCriterion.lean) · `cauchy_iff` <br> [RealSequences](../TratadoAnalisis/Chapter13/RealSequences.lean) · `cauchy_criterion` | Convergencia y condición de Cauchy son equivalentes, también para los triples originales. |

## §§13.9–13.10 · Subsucesiones y puntos límite

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 13.9.1 | [Selectors](../TratadoAnalisis/Chapter13/Selectors.lean) · `AtIndex`, `Selector` | Un selector contiene el triple de ω en ω, su funcionalidad y la prueba de crecimiento estricto sobre todos los códigos. |
| Proposición 13.9.2 | [Selectors](../TratadoAnalisis/Chapter13/Selectors.lean) · `Selector.injective`, `Selector.growth`, `Selector.cofinal` | El selector es inyectivo y su valor en k es al menos k. Todo umbral alcanzado por k se alcanza también por su imagen. |
| Definición 13.9.3 | [Selectors](../TratadoAnalisis/Chapter13/Selectors.lean) · `extract`, `graph_extract`, `extract_at`, `Subsequence`, `subsequence_iff` | La evaluación de una subsucesión coincide con la composición de los dos triples. |
| Proposición 13.9.4 | [Selectors](../TratadoAnalisis/Chapter13/Selectors.lean) · `tail_subsequence`, `Selector.comp`, `extract_comp`, `Subsequence.trans` | La traslación de índices extrae una cola. La composición de selectores expresa la transitividad. |
| Teorema 13.9.5 | [Selectors](../TratadoAnalisis/Chapter13/Selectors.lean) · `Subsequence.tends` | La cofinalidad conserva el límite en cada extracción. |
| Proposición 13.9.6 | [Selectors](../TratadoAnalisis/Chapter13/Selectors.lean) · `Subsequence.bounded`, `Subsequence.cauchy` | Las cotas y el control simultáneo de dos términos pasan a las subsucesiones. |
| Corolario 13.9.7 | [Selectors](../TratadoAnalisis/Chapter13/Selectors.lean) · `tends_iff_subsequences`, `Subsequence.refl` | La convergencia a x equivale a la convergencia de toda subsucesión a x, incluida la cola desde cero. |
| Definición 13.10.1 | [Visits](../TratadoAnalisis/Chapter13/Visits.lean) · `Cluster`, `cluster_iff_subsequence` | Un punto límite equivale al límite de una extracción por un selector estrictamente creciente. |
| Lema 13.10.2 | [Extraction](../TratadoAnalisis/Chapter13/Extraction.lean) · `numeral_pos`, `radius`, `radius_pos`, `radius_zero` | El recíproco del numeral de k + 1 es positivo y converge a cero por la propiedad arquimediana. |
| Proposición 13.10.3 | [Visits](../TratadoAnalisis/Chapter13/Visits.lean) · `Cluster.visits`, `cluster_iff_visits` <br> [Extraction](../TratadoAnalisis/Chapter13/Extraction.lean) · `picks_unique`, `least_selector` | Ser punto límite equivale a recibir visitas arbitrariamente tardías a cada precisión. En la vuelta se usan índices mínimos sucesivos. |
| Definición 13.10.4 | [Visits](../TratadoAnalisis/Chapter13/Visits.lean) · `limitPoints`, `mem_limitPoints` | El conjunto de puntos límite se forma por separación en el portador del cuerpo. |
| Proposición 13.10.5 | [Visits](../TratadoAnalisis/Chapter13/Visits.lean) · `limitPoints_singleton` | El conjunto de puntos límite de una sucesión convergente es el conjunto unitario de su límite. |
| Proposición 13.10.6 | [Visits](../TratadoAnalisis/Chapter13/Visits.lean) · `Agree.extract`, `Agree.limitPoints_eq` | Una modificación inicial finita conserva los puntos límite. |
| Proposición 13.10.7 | [Visits](../TratadoAnalisis/Chapter13/Visits.lean) · `cluster_bounds`, `limitPoints_bounded` | Las cotas globales encierran los puntos límite. Se obtiene un intervalo cerrado simétrico que los contiene. |

## §13.11 · Bolzano–Weierstrass

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 13.11.1 | [Bisection](../TratadoAnalisis/Chapter13/Bisection.lean) · `Recurrent`, `recurrent_iff` | Para cada umbral existe un término posterior o igual en el intervalo. Equivalentemente, sus índices de visita cortan todo segmento final. |
| Lema 13.11.2 | [Estimates](../TratadoAnalisis/Chapter13/Estimates.lean) · `halfUnit_pos`, `unit_split` <br> [Bisection](../TratadoAnalisis/Chapter13/Bisection.lean) · `midpoint_bounds`, `recurrent_half`, `halves`, `bisect_left`, `bisect_right`, `bisect_spec` | Se prueba que al menos una mitad es recurrente. Si lo es la izquierda se toma esa mitad. En ambos casos la anchura se reduce a la mitad. |
| Proposición 13.11.3 | [Bisection](../TratadoAnalisis/Chapter13/Bisection.lean) · `boxes`, `leftEnd`, `rightEnd`, `bisection_unique`, `boxes_recurrent`, `boxes_step`, `boxes_nested` | La regla determina de manera única ambos extremos desde −M y M. Hay recurrencia, encajamiento y una recurrencia exacta para las anchuras. |
| Lema 13.11.4 | [Bolzano](../TratadoAnalisis/Chapter13/Bolzano.lean) · `halving_zero`, `boxes_width_zero` | Las anchuras son no negativas y convergen a cero. El límite de la sucesión desplazada es a la vez el límite original y su mitad. |
| Teorema 13.11.5 | [Bolzano](../TratadoAnalisis/Chapter13/Bolzano.lean) · `boxes_cross`, `interval_point`, `boxes_unique_point`, `boxes_cluster`, `bolzano_bound`, `bolzano_weierstrass` <br> [RealSequences](../TratadoAnalisis/Chapter13/RealSequences.lean) · `bolzano_triple` | La intersección tiene un único punto. Las visitas tardías producen un selector cuya subsucesión converge a ese punto dentro de la cota dada. |
| Corolario 13.11.6 | [Bolzano](../TratadoAnalisis/Chapter13/Bolzano.lean) · `limitPoints_nonempty` | Toda sucesión acotada tiene al menos un punto límite. |

## §13.12 · Límites inferior y superior

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Teorema 13.12.1 | [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `tends_lower`, `tends_upper`, `envelope_limits` | Las envolventes tienen límites únicos. Estos son el supremo del recorrido inferior y el ínfimo del superior. |
| Definición 13.12.2 | [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `limInf`, `limSup` | El límite inferior y el superior se definen mediante esos extremos en el cuerpo para una sucesión acotada. |
| Lema 13.12.3 | [Extrema](../TratadoAnalisis/Chapter13/Extrema.lean) · `approach_lower`, `approach_upper` <br> [ExtremeLimits](../TratadoAnalisis/Chapter13/ExtremeLimits.lean) · `tail_approximation` | En cada cola hay un término a distancia menor que la precisión dada de su ínfimo y otro de su supremo. |
| Proposición 13.12.4 | [ExtremeLimits](../TratadoAnalisis/Chapter13/ExtremeLimits.lean) · `extreme_order`, `cluster_confined` | El límite inferior es menor o igual que el superior y todo punto límite está entre ambos. |
| Teorema 13.12.5 | [ExtremeLimits](../TratadoAnalisis/Chapter13/ExtremeLimits.lean) · `limInf_cluster`, `limSup_cluster` | Los dos extremos reciben visitas arbitrariamente tardías y son límites de subsucesiones. |
| Corolario 13.12.6 | [ExtremeLimits](../TratadoAnalisis/Chapter13/ExtremeLimits.lean) · `limitPoints_extrema` | Los extremos son el mínimo y el máximo del conjunto de puntos límite en el sentido del capítulo 0. |
| Teorema 13.12.7 | [ExtremeLimits](../TratadoAnalisis/Chapter13/ExtremeLimits.lean) · `convergence_extremes`, `extreme_values` <br> [Monotone](../TratadoAnalisis/Chapter13/Monotone.lean) · `tends_of_extremes` <br> [RealSequences](../TratadoAnalisis/Chapter13/RealSequences.lean) · `graph_singleton_iff` | Son equivalentes la convergencia, la igualdad de los extremos y que el conjunto de puntos límite sea unitario. En ese caso los tres valores coinciden. |
| Proposición 13.12.8 | [ExtremeLimits](../TratadoAnalisis/Chapter13/ExtremeLimits.lean) · `extremes_congr` | Para dos sucesiones acotadas eventualmente iguales coinciden ambos límites extremos. |

## Decisiones de demostración

**Unicidad y orden.** Para §§13.3.5 y 13.6.1–2, se interpola un elemento entre dos límites estrictamente ordenados. Las sucesiones quedan eventualmente a lados opuestos de ese elemento. Esta prueba permite deducir la unicidad aplicando la preservación del orden en ambos sentidos a la misma sucesión. La dependencia en Lean adelanta el resultado de §13.6.2.

**Envolventes.** El conjunto `tailSet a N` se forma como imagen del segmento final, con las definiciones de supremo e ínfimo de §4. La existencia y unicidad de los extremos dan las dos sucesiones por separación y unión de conjuntos unitarios. Para una sucesión de Cauchy se aplica el control de dos términos a media precisión. Primero se fija un término y se usa la propiedad del ínfimo sobre el otro. Después se toma el supremo sobre el primero. Esto acota la anchura de la cola sin suponer que los extremos se alcancen. Las fórmulas de §13.12.1–2 se introducen en `Monotone` para reutilizarlas en §13.8.

**Selección de índices.** En §13.10.3 la recursión se expresa mediante un predicado sobre dos códigos naturales. Cada paso impone minimalidad entre los índices posteriores al anterior que satisfacen la precisión indicada por el recíproco del numeral. La prueba de existencia y unicidad en cada paso permite separar el grafo del selector en ω × ω. La igualdad de `graph_extract` identifica el resultado con la composición de los triples.

**Bisección.** En §13.11 la regla de desempate se aplica también al intervalo degenerado. La prueba establece las desigualdades cruzadas entre extremos de índices distintos. Después aplica `TA_THM_00039_supremum_iff_intersection_positive` del capítulo 4 a sus grafos. La disminución de las anchuras da unicidad del punto común y la recurrencia da visitas arbitrariamente tardías. Para §13.12 se alcanzan los dos límites extremos mediante visitas tardías obtenidas a partir de aproximaciones al ínfimo y al supremo de cada cola.

## Ejemplos del manuscrito

El módulo [Examples](../TratadoAnalisis/Chapter13/Examples.lean) recoge cuatro comprobaciones adicionales a las entradas numeradas.

- En §13.3, `fixed_threshold_iff` prueba que exigir un mismo umbral para todas las precisiones equivale a tener una cola exactamente constante.
- En §§13.10–13.12, `alternating_tails`, `alternating_extremes` y `alternating_points` muestran que la sucesión 0, 1, 0, 1, … es acotada y divergente. Sus límites inferior y superior son 0 y 1. El conjunto de puntos límite contiene exactamente esos dos valores, de modo que 1/2 queda fuera.
- En §§13.10 y 13.12, `spike_extremes` admite cualquier valor inicial c ≥ 0 seguido de ceros. El supremo del recorrido es c y ambas envolventes se anulan desde el índice uno. La auditoría instancia la fórmula en el numeral 100.
- En §13.10, `numerals_no_cluster` prueba que la sucesión de numerales carece de puntos límite. La propiedad arquimediana permite superar cualquier candidato más uno y todos los términos posteriores mantienen esa desigualdad.

## Lógica y verificación

El tercero excluido se recibe explícitamente como `em : ∀ p : Prop, p ∨ ¬p`. Se usa, entre otros lugares, en la reflexión de desigualdades, la aproximación de extremos, el buen orden para predicados arbitrarios y la decisión lógica de recurrencia de la mitad izquierda. La existencia de un selector canónico no garantiza su cálculo uniforme a partir de cualquier presentación de la sucesión.

La [auditoría](../tests/Chapter13Audit.lean) incluye pruebas de uso sobre ambos modelos del capítulo 12, los ejemplos del manuscrito y una bisección de anchura cero. Recorre las declaraciones de los dieciséis módulos, incluidas las privadas y las generadas, y solo admite `propext` y `Quot.sound`. Inspecciona las dependencias locales de tipos y pruebas para comprobar la independencia de los modelos concretos y el uso de las construcciones de envolventes, selectores e intervalos.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter13Audit.lean
python3 scripts/check_release_v020.py
```

El [verificador acumulativo](../scripts/check_release_v020.py) controla por separado el inventario posterior a la versión v0.2.0 y las huellas históricas de dicha versión.
