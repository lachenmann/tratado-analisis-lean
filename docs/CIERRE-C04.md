# Cotejo formal del capítulo 4 · Cuerpos ordenados y el problema de la completitud

La referencia es la [edición pública del capítulo 4](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-4-cuerpos-ordenados-y-el-problema-de-la-completitud.html). La tabla coteja las 36 entradas de §§4.1–4.8. Los portadores son conjuntos `ZFSet`, las operaciones son relaciones que dan valores únicos en su portador y las funciones conjuntistas se evalúan por sus grafos. Los cuerpos de los teoremas abstractos son arbitrarios.

Se reutilizan el [inventario de correspondencias](CORRESPONDENCIA.md) y los prerrequisitos certificados de [incompletitud racional](PREREQUISITES-P01.md), [valor absoluto](PREREQUISITES-P02.md), [equivalencias de completitud](PREREQUISITES-P03.md) y [numerales](PREREQUISITES-P04.md). En las tablas, «Exacta» indica el mismo enunciado sobre los portadores del tratado, aunque la prueba pueda variar. «Puente» señala una equivalencia o un transporte formal a la interfaz del manuscrito. «Nuevo» indica un enunciado que faltaba.

## §4.1 · Cuerpos ordenados

| Entrada | Declaraciones Lean | Alcance y diferencias |
|---|---|---|
| 4.1.1 | `IsOrderedFieldFoundational`, `TA_DEF_00067_isOrderedField_iff` | Exacta. Cuerpo, orden total, monotonía por traslación y clausura de los no negativos bajo producto. |
| 4.1.2 | `field_mul_zero_bilateral`, `rel_mul_opposite_right_manual`, `field_mul_opposite_left`, `field_mul_opposites_eq`, `field_mul_left_cancel_nonzero`, `field_mul_eq_zero_or`, `rel_mul_nonzero_of_nonzero_manual` | Puentes y nuevas cláusulas sobre un cuerpo sin orden. La absorción, los signos del producto, la cancelación y la forma negativa del producto no nulo no necesitan tercero excluido. La cláusula disyuntiva lo recibe explícitamente como `em`. |
| 4.1.3 | `difference_nonnegative_iff`, `opposite_reverses_le_iff`, `ordered_zero_lt_one_manual`, `square_nonnegative`, `rel_mul_positive_positive_manual`, `rel_inverse_positive_manual`, `rel_inverse_strict_antitone_manual`, `add_right_strict_iff`, `mul_right_strict_iff_of_positive` | Se cubren las nueve cláusulas. Los nuevos bicondicionales reúnen preservación y reflexión. La séptima obtiene la positividad del inverso junto con la antitonicidad estricta. Solo se usa la totalidad positiva del orden. |
| 4.1.4 | `rationals_orderedField`, `TA_PRO_00068_ordered_field_package` | Exacta para el cociente racional, las operaciones y el orden del capítulo 3. La primera declaración tiene el predicado abstracto de 4.1.1 como conclusión. |
| 4.1.5 | `CanonicalNumeralGraphManual`, `TA_DEF_00068_exists_unique_graph_manual`, `canonicalNumeralTriple`, `canonicalNumeralTriple_value_iff_graph`, `canonicalNumeralTriple_exists_unique` | Puente del grafo recursivo histórico a la única función conjuntista con valor cero en cero y ley del sucesor. |
| 4.1.6 | `TA_PRO_00069_numeral_arithmetic_order`, `NumeralValue` | Exacta sobre valores del mismo grafo y sobre los naturales de `omegaTA`. Preserva unidad, suma y producto, conserva el orden estricto, es inyectiva y preserva y refleja el orden débil. Las inducciones con códigos quedan dentro de la prueba. |
| 4.1.7 | `IsSubfieldRelationalManual`, `isSubfieldRelational_iff_manual`, `subfield_isField` | Definición exacta. El puente demuestra las leyes de cuerpo en el subportador con las operaciones restringidas por pertenencia. |
| 4.1.8 | `PrimeSubfieldFamilyManual`, `mem_primeSubfieldFamily_iff_manual`, `ambient_mem_primeSubfieldFamily_manual`, `PrimeSubfieldCoreManual`, `mem_primeSubfieldCore_iff_manual` | Exacta. La familia se separa en la potencia del portador y contiene al cuerpo ambiente. La pertenencia al primo es pertenencia a todos los miembros de esa familia. |
| 4.1.9 | `TA_PRO_00070_primeSubfield_manual`, `primeSubfieldCore_isSubfield_manual`, `primeSubfieldCore_subset_subfield_manual` | Exacta sobre cuerpos. El primo es subcuerpo y está contenido en cualquier subcuerpo. |
| 4.1.10 | `TA_COR_00011_numerals_in_prime_manual` | Exacta, incluso sin orden. Todo valor del grafo canónico de un natural conjuntista pertenece al primo. |
| 4.1.11 | `orderedField_dense` | Nuevo. Entre dos elementos estrictamente ordenados se construye su punto medio. Basta la estructura de cuerpo ordenado. |

## §§4.2–4.3 · Valor absoluto e intervalos

| Entrada | Declaraciones Lean | Alcance y diferencias |
|---|---|---|
| 4.2.1 | `IsAbsoluteValue`, `TA_DEF_00071_absolute_exists_unique`, `absolute_of_nonnegative`, `absolute_of_nonpositive` | Exacta. El máximo de un elemento y su opuesto se caracteriza por pertenencia al par y ambas desigualdades. Existencia y unicidad por totalidad positiva. |
| 4.2.2 | `absolute_nonnegative`, `absolute_zero_iff`, `absolute_opposite`, `absolute_bounds`, `absolute_mul`, `absolute_le_iff` | Las seis cláusulas de P02 son relacionales y se especializan a los valores únicos. El último bicondicional vale aun sin imponer que el radio sea no negativo. |
| 4.2.3 | `TA_THM_00035_triangle` | Exacta. Todos los términos son valores de las operaciones y del valor absoluto del cuerpo dado. |
| 4.2.4 | `TA_COR_00010_reverse_triangle`, `TA_COR_00010_reverse_triangle_exists` | Exacta. La segunda firma explicita la existencia de los valores intermedios de las diferencias y los valores absolutos. |
| 4.3.1 | `closedInterval`, `openInterval`, `leftClosedInterval`, `rightClosedInterval` y sus cuatro lemas de pertenencia | Nuevos conjuntos separados en el portador. Las cuatro combinaciones de extremos coinciden con el texto, sin exigir que estén ordenados de antemano. |
| 4.3.2 | `closedInterval_inhabited_iff`, `openInterval_inhabited_iff`, `closedInterval_ne_empty_iff`, `openInterval_ne_empty_iff` | Nuevas firmas. El cerrado está habitado si y solo si el primer extremo es menor o igual al segundo. El abierto exige desigualdad estricta y usa el punto medio. Las formas con testigo no usan `em`. Para la no vaciedad negativa se explicita `em` en la extracción del testigo. |
| 4.3.3 | `mem_centeredInterval_iff_absolute` | Nuevo. Las ecuaciones de suma identifican los extremos y la diferencia con el centro. Trasladar y reflejar el orden reduce la pertenencia al criterio de 4.2.2. El resultado se aplica al radio no negativo del texto y vale también sin esa restricción. |

## §§4.4–4.6 · Arquimedianidad, densidad del primo, supremo e ínfimo

| Entrada | Declaraciones Lean | Alcance y diferencias |
|---|---|---|
| 4.4.1 | `IsArchimedeanGraphEditorialManual`, `archimedean_iff_numeral_image_unbounded` | Definición exacta. Cada elemento del cuerpo queda estrictamente por debajo de algún valor del grafo canónico de numerales. El puente con `em` coteja la formulación clásica de que su imagen carece de cota superior. |
| 4.4.2 | `HasSmallNumeralReciprocals`, `archimedean_iff_small_numeral_reciprocals` | Nuevo bicondicional. Cada positivo domina estrictamente un recíproco positivo del numeral de un natural conjuntista no nulo. La ida reutiliza el lema histórico de recíprocos pequeños. La vuelta usa totalidad positiva e inversión estricta entre positivos, sin `em`. |
| 4.4.3 | `rational_canonical_numeral_graph`, `rational_canonical_numeral_triple`, `rational_archimedean_iff_chapter03`, `rational_archimedean_editorial` | Puente probado. La recursión abstracta en ℚ da el mismo grafo y triple que la incrustación del capítulo 3. Las dos propiedades arquimedianas son equivalentes con el orden racional canónico. |
| 4.5.1 | `IsOrderDenseSubsetManual`, `TA_THM_00036_prime_dense_archimedean_manual` | Exacta. El punto entre elementos del cuerpo ambiente pertenece al subcuerpo primo. Lean recibe `em` explícito para hallar el primer índice mediante buen orden y para un paso de comparación en la prueba histórica. No se afirma un algoritmo para cuerpos arbitrarios. |
| 4.5.2 | `archimedean_subfield_dense`, `orderDense_mono_manual` | Puente probado. Todo subcuerpo contiene al primo y hereda su densidad en el cuerpo ambiente. Se conserva la hipótesis `em` del resultado anterior. |
| 4.6.1 | `IsUpperBound`, `IsSupremum`, `HasSupremumProperty`, `IsCompleteOrderedFieldFoundational`, `HasSupremumPropertyPositive` | Exacta. Los subconjuntos no vacíos y acotados superiormente admiten menor cota superior. La variante positiva pide un elemento del subconjunto. La auditoría verifica existencia única a partir de la propiedad y la antisimetría. El enunciado es existencial y no proporciona un algoritmo para hallar el supremo. |
| 4.6.2 | `TA_PRO_00076_infimum_from_supremum_manual`, `infimum_from_supremum_positive` | Exacta. La imagen por opuestos se obtiene por separación y cambia cotas superiores por inferiores. La versión con no vaciedad usa `em` para obtener un elemento. La versión con testigo no lo necesita. |
| 4.6.3 | `TA_THM_00037_archimedean_graph_manual`, `TA_THM_00037_archimedean_editorial_manual` | Exacta por el puente entre las dos escrituras del orden estricto. La prueba histórica descarta cotas de la imagen de los numerales y extrae los testigos de fallo de una cota con `em`. |
| 4.6.4 | `TA_THM_00036_prime_dense_complete_manual` | Exacta. Compone la arquimedianidad del cuerpo completo con la densidad del primo, con `em` explícito. |
| 4.6.5 | `TA_PRO_00077_rationals_not_complete`, `isSupremum_iff_ratSupremum` | Exacta. El conjunto racional del capítulo 3 es el contraejemplo a la propiedad abstracta del supremo. |

La densidad del orden de 4.1.11 pide un elemento de todo el cuerpo. En 4.5 y 4.6.4 el testigo debe pertenecer a un subcuerpo dado.

## §§4.7–4.8 · Equivalencias de completitud y programa de completación

| Entrada | Declaraciones Lean | Alcance y diferencias |
|---|---|---|
| 4.7.1 | `HasSeparationProperty`, `HasSeparationPropertyPositive`, `separation_iff_positive` | Exacta para dos subconjuntos cualesquiera del cuerpo. Ambas versiones producen un separador. Para pasar de no vaciedad a testigos se usa `em`. |
| 4.7.2 | `TA_THM_00038_supremum_iff_separation`, `TA_THM_00038_supremum_iff_separation_positive` | Exacta. La prueba positiva construye por separación el conjunto de cotas superiores. La envolvente editorial recibe `em`. |
| 4.7.3 | `HasClosedIntervalIntersectionProperty`, `HasClosedIntervalIntersectionPositive`, `CrossOrdered`, `ClosedIntervalIntersection`, `interval_intersection_iff_positive`, `mem_closedIntervalIntersection_iff_intervals` | Exacta y con puente de pertenencia a los intervalos de 4.3.1. El índice es un conjunto arbitrario. Los dos grafos son totales y unívocos sobre él. La hipótesis compara el extremo izquierdo de cada índice con el extremo derecho de **cada** índice, y la conclusión usa los dos extremos del mismo índice. El puente de no vaciedad usa `em` al extraer un índice o un punto común. |
| 4.7.4 | `TA_THM_00039_complete_iff_intersection`, `TA_THM_00039_supremum_iff_intersection_positive` | Exacta. Las imágenes de las familias y las proyecciones de `A × B` corresponden a las dos implicaciones. La versión positiva usa los testigos aportados y la editorial recibe `em`. |
| 4.7.5 | `TA_COR_00014_four_completeness_formulations`, `TA_COR_00014_four_completeness_formulations_positive`, `HasInfimumProperty`, `HasInfimumPropertyPositive` | Exacta. La propiedad del supremo es equivalente a cada una de las otras tres. La versión con testigos evita `em`. |
| 4.8.1 | `IsOrderedFieldEmbeddingTriple`, `orderedFieldEmbeddingTriple_of_existing` | Puente a la firma del manuscrito. La incrustación es un triple inyectivo entre cuerpos ordenados, conserva cero, uno, suma y producto, y preserva y refleja el orden. La interfaz histórica con un mapa auxiliar satisface esta definición sobre el mismo triple. |
| 4.8.2 | `IsRationalOrderedCompletion` | Nueva definición sobre los racionales canónicos y el triple de 4.8.1. Sus únicas exigencias son completitud del cuerpo de destino e incrustación. |
| 4.8.3 | `orderedFieldEmbedding_image_isSubfield`, `rationalOrderedCompletion_image_dense`, `rationalOrderedCompletion_between` | Nuevo para un triple arbitrario. La imagen conjuntista es un subcuerpo. El punto intermedio aporta un racional y su valor en ese mismo triple. El tercero excluido interviene en la arquimedianidad y la densidad del primo, sin elección de preimágenes. |

## Entradas de contexto

- §4.0 motiva la abstracción a partir de la incompletitud racional.
- §4.9 recapitula los resultados.
- §4.10 reúne las notas bibliográficas.
- §4.11 presenta la transición a las cortaduras de Dedekind. En §4.8 se coteja la definición de completación y se demuestra una propiedad de cualquier completación dada. La construcción concreta y la unicidad de una completación quedan fuera de este capítulo.

La [auditoría del capítulo](../tests/Chapter04Audit.lean) prueba casos de uso de las firmas y registra las dependencias de las nuevas declaraciones. El verificador acumulativo elabora los módulos nuevos con `warningAsError` y conserva los 185 archivos certificados y las 1230 huellas históricas.
