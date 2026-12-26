# Capítulo 14 · Series numéricas

El capítulo contiene 66 entradas numeradas en §§14.1–14.12 de la [edición publicada](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-14-series-numericas.html). Se cotejaron los trece archivos `_tratado-cap14-00.md` a `_tratado-cap14-12.md` de la [revisión del manuscrito](https://github.com/lachenmann/matematica-abierta/tree/60b09772b9ddba2b191f99a44b8381ad039bb0e8/libros/capitulos). El inventario reúne 9 definiciones, 4 notaciones, 19 proposiciones, 10 lemas, 17 teoremas y 7 corolarios. La introducción §14.0 distingue términos, sumas parciales y valor de la suma.

La [interfaz pública](../TratadoAnalisis/Chapter14/RealSeries.lean) reúne los veinte módulos. El siguiente ejemplo expresa el criterio geométrico sobre un cuerpo ordenado completo arbitrario.

```lean
import TratadoAnalisis.Chapter14.RealSeries

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13 TratadoAnalisis.Chapter14

example {F : OrderedFieldData} (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (r : El F) : Summable (powers r) ↔ mag r < 1 :=
  geometric_iff em C
```

## Dominio de la suma y representación

Cada `a : RealSeq F` representa un triple de ω en el portador del cuerpo del [capítulo 12](CIERRE-C12.md). El [capítulo 13](CIERRE-C13.md) prueba que evaluar su grafo y volver a construirlo son operaciones inversas. En particular, la sucesión armónica es `radius F`, cuyo término n es el recíproco del numeral del natural n+1. La convergencia se entiende en el sentido de ε e índices finales de §13.3.

- `sums a n` siempre existe. La recursión se ejecuta sobre los códigos naturales de ω y se transporta al espacio de triples con `onSequences`. Esto permite demostrar la misma recurrencia y unicidad que el manuscrito obtiene incorporando el índice al estado.
- `SumsTo a x` significa que las sumas parciales tienden a x. El valor `total em h` exige una prueba `h : Summable a`. La equivalencia `sum_value` identifica el valor de la función conjuntista con ese límite.
- `partial_sums_function`, `partial_sums_value`, `graph_series_cauchy` y `sum_supremum` expresan el operador, su evaluación, el criterio de Cauchy y el supremo del recorrido de las sumas no negativas en los objetos originales.
- `absoluteSeries` y `conditionalSeries` se obtienen por separación. `absolute_proper` prueba que la primera clase está estrictamente contenida en `convergentSeries` y que la segunda es no vacía.

## Correspondencia por entrada

Las referencias de la tabla usan el espacio de nombres `TratadoAnalisis.Chapter14`. Cada enlace conduce al módulo de la prueba. Las hipótesis `em` y `C` se indican en las firmas cuando hacen falta.

## §14.1 · Serie, sumas parciales y convergencia

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 14.1.1 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `sums`, `sums_unique`, `operator_function`, `operator_value` | La recursión da una única sucesión. El operador sobre triples está definido en todo el espacio de sucesiones. |
| Notación 14.1.2 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `sums_zero`, `sums_step` | La suma de índice n comprende los términos de 0 a n, ambos incluidos. |
| Proposición 14.1.3 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `recover`, `sums_injective` | Se recupera el término inicial y cada término posterior es la diferencia de dos sumas consecutivas. |
| Definición 14.1.4 | [RealSeries](../TratadoAnalisis/Chapter14/RealSeries.lean) · `sumMap`, `sum_function`, `sum_value` | La suma es una función conjuntista cuyo dominio es exactamente el de las series convergentes. |
| Notación 14.1.5 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `SumsTo`, `Summable`, `Diverges`, `total`, `total_iff` | La igualdad numérica equivale al límite de las sumas parciales. Evaluar la suma exige convergencia. |
| Proposición 14.1.6 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `stable`, `finite_sum` | Cuando la sucesión se anula después de N, la suma es la suma parcial de índice N. |

## §14.2 · Cauchy, término general y serie armónica

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Notación 14.2.1 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `block` | El bloque posterior a n y terminado en m se define por diferencia. En el caso auxiliar m = n vale cero. |
| Proposición 14.2.2 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `recover`, `block_step`, `block_join`, `block_split` | Se añaden términos, se recompone la suma parcial y se descompone un bloque en dos. |
| Teorema 14.2.3 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `SmallBlocks`, `small_blocks`, `series_cauchy` | Los bloques suficientemente tardíos son pequeños si y solo si la serie converge. |
| Teorema 14.2.4 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `terms_zero` | Se aplica el criterio a bloques de un solo término. |
| Corolario 14.2.5 | [Series](../TratadoAnalisis/Chapter14/Series.lean) · `divergence`, `nonzero_limit` | La falta de límite cero excluye la convergencia de la serie, en particular cuando el límite es distinto de cero. |
| Lema 14.2.6 | [Blocks](../TratadoAnalisis/Chapter14/Blocks.lean) · `block_const`, `block_lower`, `block_upper` | Un bloque de longitud d con cota inferior c suma al menos el numeral de d multiplicado por c. |
| Proposición 14.2.7 | [Blocks](../TratadoAnalisis/Chapter14/Blocks.lean) · `harmonicBlock`, `harmonic_bounds`, `harmonic_diverges` | Los términos armónicos tienden a cero por §13.10.2. Cada bloque de n+1 a 2n+1 suma al menos 1/2. |

## §14.3 · Series geométricas

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 14.3.1 | [Geometric](../TratadoAnalisis/Chapter14/Geometric.lean) · `powers`, `power_zero`, `power_step`, `powers_unique`, `power_add` | La potencia de índice cero vale uno para toda base, incluido cero. El grafo sobre el producto se verifica en RootMap. |
| Proposición 14.3.2 | [Geometric](../TratadoAnalisis/Chapter14/Geometric.lean) · `geometric_identity` | La identidad finita multiplicada por 1−r también es válida en r = 1. |
| Lema 14.3.3 | [Geometric](../TratadoAnalisis/Chapter14/Geometric.lean) · `power_mag` | El valor absoluto conmuta con cada potencia natural. |
| Teorema 14.3.4 | [Geometric](../TratadoAnalisis/Chapter14/Geometric.lean) · `powers_zero` | Las potencias del módulo decrecen hacia un punto fijo de la multiplicación por el módulo. Ese punto es cero. |
| Teorema 14.3.5 | [Geometric](../TratadoAnalisis/Chapter14/Geometric.lean) · `gap_ne`, `geometric_sum` | El módulo menor que uno garantiza que 1−r es invertible. La suma es su inverso. |
| Proposición 14.3.6 | [Geometric](../TratadoAnalisis/Chapter14/Geometric.lean) · `powers_large`, `large_diverges` | Si el módulo es al menos uno, cada potencia tiene módulo al menos uno. |
| Teorema 14.3.7 | [Geometric](../TratadoAnalisis/Chapter14/Geometric.lean) · `geometric_iff`, `geometric_sum` | Quedan determinados el dominio de convergencia y el valor de la suma geométrica. |

## §14.4 · Series no negativas

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Proposición 14.4.1 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `Nonneg`, `rising_sums`, `sums_nn`, `block_nn` | Las sumas parciales de términos no negativos son no negativas y crecientes. |
| Teorema 14.4.2 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `nonneg_iff`, `nonneg_sum` | La acotación superior de las sumas parciales equivale a la convergencia y su supremo es la suma. |

## §14.5 · Comparación directa

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Proposición 14.5.1 | [Blocks](../TratadoAnalisis/Chapter14/Blocks.lean) · `sums_le`, `blocks_le` | La comparación finita solo necesita desigualdades en los índices del segmento considerado. |
| Teorema 14.5.2 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `direct_comparison`, `compare_divergence` | La mayorante sumable da convergencia y orden de las sumas. La divergencia de la menorante se transmite. |
| Corolario 14.5.3 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `compare_eventual`, `compare_divergence` | La comparación eventual conserva las implicaciones de convergencia y divergencia. |

## §14.6 · Comparación por límite

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Proposición 14.6.1 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `scale_sums`, `scale_series`, `scale_iff` | Se transporta la suma al multiplicar por un escalar. La equivalencia usa un escalar no nulo. |
| Definición 14.6.2 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `quotient_rule`, `quo_zero`, `quo_value`, `quotient` | Se fija el valor cero en los denominadores nulos y se prueba la fórmula usual en los restantes. |
| Lema 14.6.3 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `quotient_bounds` | Para límite positivo ℓ se obtienen las cotas multiplicativas ℓ/2 y ℓ+ℓ/2. |
| Teorema 14.6.4 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `limit_comparison` | Con denominador eventualmente positivo y límite positivo, las dos series no negativas convergen o divergen juntas. |
| Corolario 14.6.5 | [Comparison](../TratadoAnalisis/Chapter14/Comparison.lean) · `zero_comparison` | Para límite cero se obtiene la implicación desde la mayorante. Los dos ejemplos de Boundary prueban que esta implicación es unilateral. |

## §14.7 · Condensación de Cauchy

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 14.7.1 | [Condensation](../TratadoAnalisis/Chapter14/Condensation.lean) · `dyad`, `dyad_step`, `dyad_unique`, `condensed` | El índice diádico nace en uno y se duplica. Su numeral en el cuerpo multiplica al término de ese índice. |
| Proposición 14.7.2 | [Condensation](../TratadoAnalisis/Chapter14/Condensation.lean) · `dyad_growth`, `dyad_strict`, `dyad_num` | El índice diádico k-ésimo alcanza al menos k+1 y su numeral real coincide con la potencia de base 1+1. |
| Lema 14.7.3 | [Condensation](../TratadoAnalisis/Chapter14/Condensation.lean) · `half_dyad`, `chunks`, `chunk_bounds`, `condensed_nn` | Cada bloque diádico está entre la mitad del siguiente término condensado y el término condensado actual. |
| Proposición 14.7.4 | [Condensation](../TratadoAnalisis/Chapter14/Condensation.lean) · `telescope`, `shifted_sums`, `chunks_sum`, `condensation_bounds` | Se cancelan extremos interiores y se comparan las sumas parciales de las dos series. |
| Teorema 14.7.5 | [Condensation](../TratadoAnalisis/Chapter14/Condensation.lean) · `condensation` | Las estimaciones transportan las cotas superiores de las sumas parciales en ambas direcciones. |
| Corolario 14.7.6 | [Condensation](../TratadoAnalisis/Chapter14/Condensation.lean) · `harmonic_condensation` | La condensada de la armónica tiene cada término al menos igual a 1/2. La prueba es independiente de la divergencia por bloques. |
| Proposición 14.7.7 | [Condensation](../TratadoAnalisis/Chapter14/Condensation.lean) · `sparse`, `sparse_nn`, `sparse_example` | Los unos se sitúan inmediatamente después de los índices diádicos de orden positivo. La condensada converge y la serie original diverge. |

## §14.8 · Convergencia absoluta y condicional

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 14.8.1 | [Absolute](../TratadoAnalisis/Chapter14/Absolute.lean) · `magnitudes`, `Absolute`, `Conditional` | La convergencia condicional exige convergencia ordinaria y divergencia de la serie de magnitudes. |
| Lema 14.8.2 | [Absolute](../TratadoAnalisis/Chapter14/Absolute.lean) · `finite_triangle`, `block_triangle` | La desigualdad triangular se demuestra para sumas parciales y para bloques posteriores. |
| Teorema 14.8.3 | [Absolute](../TratadoAnalisis/Chapter14/Absolute.lean) · `absolute_summable`, `absolute_bound` | El control de bloques da convergencia ordinaria. El módulo de la suma queda acotado por la suma de magnitudes. |
| Corolario 14.8.4 | [Absolute](../TratadoAnalisis/Chapter14/Absolute.lean) · `domination`, `absolute_divergence` | Las cotas eventuales comparan la serie de magnitudes con una mayorante convergente o una menorante divergente. |
| Proposición 14.8.5 | [Absolute](../TratadoAnalisis/Chapter14/Absolute.lean) · `absolute_add`, `absolute_scale` | La convergencia absoluta se conserva al sumar y al multiplicar por un escalar, incluso si es cero. |
| Teorema 14.8.6 | [Absolute](../TratadoAnalisis/Chapter14/Absolute.lean) · `paired`, `paired_sums`, `paired_conditional` | Los pares de términos armónicos opuestos dan suma cero. Las sumas impares de las magnitudes duplican las sumas armónicas. |

## §14.9 · Criterios de razón y raíz

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Lema 14.9.1 | [PowerBounds](../TratadoAnalisis/Chapter14/PowerBounds.lean) · `power_strict`, `power_reflect`, `power_variation` | Para el exponente k+1 se verifica la cota del incremento por (k+1)Mᵏ(v−u), con coeficiente expresado como numeral. |
| Teorema 14.9.2 | [Roots](../TratadoAnalisis/Chapter14/Roots.lean) · `root_exists`, `root_spec`, `root_pos`, `root_mono` | Se toma el supremo de los candidatos no negativos. Las dos desigualdades estrictas se excluyen mediante la cota de variación. |
| Notación 14.9.3 | [RootMap](../TratadoAnalisis/Chapter14/RootMap.lean) · `rootDomain`, `root_function`, `root_value`, `root_power` | El dominio es el producto de los índices positivos y los radicandos no negativos. Se verifica la identidad sobre potencias. |
| Definición 14.9.4 | [Roots](../TratadoAnalisis/Chapter14/Roots.lean) · `roots`, `roots_nn`, `roots_pow` | El término cero se asigna por separado. La potencia de índice n positivo recupera el módulo del término n. |
| Lema 14.9.5 | [RootLimits](../TratadoAnalisis/Chapter14/RootLimits.lean) · `constantRoots`, `const_root_limit`, `scaled_root_limit` | Las raíces de una constante positiva tienden a uno. Se comparan con potencias geométricas a ambos lados de uno. |
| Teorema 14.9.6 | [RootTest](../TratadoAnalisis/Chapter14/RootTest.lean) · `root_upper_test`, `root_lower_test`, `root_test` | Se demuestran ambas pruebas con cotas eventuales y el criterio con límite ordinario. |
| Teorema 14.9.7 | [Ratio](../TratadoAnalisis/Chapter14/Ratio.lean) · `ratios`, `ratio_step`, `ratios_nn`, `ratio_upper_test`, `ratio_lower_test`, `ratio_test` | Las razones se totalizan. Solo se cancelan denominadores en la cola donde se han probado no nulos. |
| Proposición 14.9.8 | [Ratio](../TratadoAnalisis/Chapter14/Ratio.lean) · `ratio_upper`, `ratio_lower`, `ratio_root_limit` | Las dos cotas geométricas y las raíces de constantes conducen al límite de raíces, también para límite de razones nulo. |
| Proposición 14.9.9 | [Boundary](../TratadoAnalisis/Chapter14/Boundary.lean) · `harmonic_ratio_limit`, `telescopic_ratio_limit`, `boundary_examples` | La armónica diverge y la serie de productos de términos armónicos consecutivos suma uno. Para ambas, razones y raíces tienden a uno. |

## §14.10 · Reordenamientos

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 14.10.1 | [Permutations](../TratadoAnalisis/Chapter14/Permutations.lean) · `index_bijective`, `permute`, `permute_graph`, `permute_at`, `permute_index` | La reordenación por una biyección de ω es la composición de triples. Se verifica su traducción desde los códigos naturales. |
| Lema 14.10.2 | [FiniteRanges](../TratadoAnalisis/Chapter14/FiniteRanges.lean) · `mask`, `DistinctThrough`, `finite_identity`, `finite_abs_bound` | Una máscara conserva cada índice visitado una sola vez. La suma finita resultante queda acotada en magnitud por la suma de módulos. |
| Lema 14.10.3 | [Rearrangements](../TratadoAnalisis/Chapter14/Rearrangements.lean) · `tail_estimate`, `captured_tail` | Después de capturar un prefijo se controla la diferencia de sumas por un bloque de magnitudes posteriores al prefijo. |
| Teorema 14.10.4 | [Rearrangements](../TratadoAnalisis/Chapter14/Rearrangements.lean) · `captured_sum`, `captured_absolute`, `both_sums`, `rearrangement` | Se conservan la suma ordinaria y la suma de magnitudes. La versión para biyecciones conjuntistas figura en Permutations. |
| Proposición 14.10.5 | [Rearrangements](../TratadoAnalisis/Chapter14/Rearrangements.lean) · `finite_support` | Si la permutación fija los índices tardíos, las sumas parciales terminan coincidiendo, incluso bajo convergencia condicional. |
| Proposición 14.10.6 | [Shuffle](../TratadoAnalisis/Chapter14/Shuffle.lean) · `shuffle_bijective`, `shuffled_blocks`, `harmonic_rising`, `shuffled_limit`, `changed_sum` | La enumeración de dos positivos y un negativo por triple cambia la suma de cero a un valor al menos igual a 1/2. |

## §14.11 · Series alternadas y resto

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 14.11.1 | [Leibniz](../TratadoAnalisis/Chapter14/Leibniz.lean) · `alternate`, `sign_even`, `sign_odd`, `alternate_even`, `alternate_odd`, `alternate_mag` | La potencia de −1 fija los signos a partir del positivo y conserva las magnitudes. |
| Lema 14.11.2 | [Leibniz](../TratadoAnalisis/Chapter14/Leibniz.lean) · `parity_bounds`, `even_gap`, `odd_le_even`, `parity_limits`, `parity_limit_order` | Las sumas impares crecen, las pares decrecen y ambas familias tienen límites. La diferencia es la magnitud impar. |
| Teorema 14.11.3 | [Leibniz](../TratadoAnalisis/Chapter14/Leibniz.lean) · `leibniz` | Si las magnitudes decrecen hacia cero, los límites coinciden y la suma queda entre cada par de sumas parciales. |
| Corolario 14.11.4 | [Remainders](../TratadoAnalisis/Chapter14/Remainders.lean) · `enclose_sum`, `consecutive_bounds`, `leibniz_remainder` | Se prueba el encierro según la paridad, el signo del error y la cota por la magnitud del primer término omitido. |
| Corolario 14.11.5 | [Leibniz](../TratadoAnalisis/Chapter14/Leibniz.lean) · `leibniz_iff` | Con magnitudes no negativas decrecientes, la convergencia equivale a su límite cero. |
| Proposición 14.11.6 | [Remainders](../TratadoAnalisis/Chapter14/Remainders.lean) · `alternating_harmonic` | La armónica alternada converge por Leibniz y su serie absoluta es la armónica divergente. |
| Proposición 14.11.7 | [Remainders](../TratadoAnalisis/Chapter14/Remainders.lean) · `gaps`, `gaps_diverge`, `gaps_example` | Intercalar ceros entre términos armónicos da magnitudes nulas en el límite. La serie alternada sigue divergiendo. |

## §14.12 · Criterio de la raíz con límite superior finito

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Teorema 14.12.1 | [RootTest](../TratadoAnalisis/Chapter14/RootTest.lean) · `TestResult`, `limsup_test` | Se aplica el criterio a raíces acotadas mediante el límite de las envolventes superiores. El caso de igualdad se resuelve con los dos ejemplos de Boundary. |

## Construcciones y alcance

En [RootMap](../TratadoAnalisis/Chapter14/RootMap.lean), `power_function` y `power_value` dan el grafo y la evaluación de la potencia en el producto del cuerpo por ω. La convención 0⁰ = 1 se deduce del valor inicial. El argumento natural de `root em C h n` codifica el grado n+1. La existencia de la raíz usa el supremo del conjunto de candidatos, la estimación finita de §14.9.1 y un incremento suficientemente pequeño obtenido con los recíprocos de los numerales. `root_scale` prueba la identidad de §14.9.5 para el producto por una potencia.

El predicado `TestResult a L` reúne la no negatividad de L, la convergencia absoluta para L < 1 y la divergencia por el término general para 1 < L. El criterio de razón exige `EventuallyNonzero a`. La versión de §14.12 exige `Bounded (roots em C a)`. En [Boundary](../TratadoAnalisis/Chapter14/Boundary.lean), `AtBoundary` comprueba simultáneamente los límites de razones y raíces y el límite superior de las raíces. Para el contraste de §14.6.5, `zero_comparison_examples` usa el mismo denominador constante uno y compara los numeradores geométrico de base 1/2 y armónico.

En [Permutations](../TratadoAnalisis/Chapter14/Permutations.lean), `triple_rearrangement` acepta cualquier `BijectiveTriple omegaTA omegaTA g`. La demostración construye valores y preimágenes para cada prefijo finito por inducción. En [Shuffle](../TratadoAnalisis/Chapter14/Shuffle.lean), la permutación explícita envía 3k, 3k+1 y 3k+2 a 4k, 4k+2 y 2k+1, respectivamente. `shuffled_blocks` identifica cada suma al final del triple con un bloque armónico. `interlace_three` recupera la convergencia de toda la sucesión de sumas parciales.

Se recibe el tercero excluido como parámetro `em : ∀ p : Prop, p ∨ ¬p`. Interviene, por ejemplo, al definir el cociente totalizado y al comparar límites. Las funciones de suma y raíz tienen una especificación extensional. Para calcularlas de forma efectiva a partir de nombres de reales arbitrarios harían falta datos adicionales.

## Verificación

La [auditoría del capítulo](../tests/Chapter14Audit.lean) comprueba 33 ejemplos e inspecciona tipos y pruebas, incluidas las declaraciones generadas. Solo admite `propext` y `Quot.sound`. También comprueba la independencia de los modelos concretos y la presencia de los pasos matemáticos principales. Los ejemplos de uso incluyen las dos completaciones del capítulo 12.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter14Audit.lean
python3 scripts/check_release_v020.py
```

El [verificador acumulativo](../scripts/check_release_v020.py) controla el inventario de fuentes y la regresión de las 1.230 huellas históricas de v0.2.0 por separado.
