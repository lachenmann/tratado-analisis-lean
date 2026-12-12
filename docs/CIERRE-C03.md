# Cotejo formal del capítulo 3 · Los números racionales

El manuscrito «Los números racionales» (`TA-0006`) contiene **63 fichas con identificador** en §§3.1–3.9. La [edición pública del capítulo 3](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-3-los-numeros-racionales.html) presenta 64 entradas numeradas. La [observación 3.5.3](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-3-los-numeros-racionales.html#ta-no-identificacion-z-q) corresponde al párrafo final de 3.5.2 en el manuscrito. Se conserva aquí su referencia editorial sin asignarle un identificador nuevo.

Las variables del tratado recorren conjuntos `ZFSet`. Los naturales son elementos de `omegaTA`, los enteros son clases de diferencias formales y los racionales son clases completas de pares de enteros. Los nombres Lean se presentan sin sus espacios de nombres. Los módulos de [incrustaciones](../TratadoAnalisis/Rationals/Chapter03Embedding.lean), [operaciones y representantes](../TratadoAnalisis/Rationals/Chapter03Operations.lean) y [paridad](../TratadoAnalisis/Rationals/Chapter03Parity.lean) conectan las construcciones históricas con las formulaciones del capítulo.

## §§3.1–3.2 · Enteros preparatorios y cociente racional

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.1.1 | `TA_LEM_00009_intMul_cancel_left` | Si `r` es un entero no nulo y los productos `r x` y `r y` tienen el mismo valor `z`, entonces `x = y`. |
| 3.1.2 | `TA_LEM_00010_intLE_translation_iff` | Dados los valores de `x + z` e `y + z`, la traslación por `z` preserva y refleja el orden entero. |
| 3.1.3 | `TA_LEM_00011_intLE_mul_positive_iff` | Dados los valores de `x r` e `y r`, multiplicar a la derecha por `r > 0` preserva y refleja el orden entero. |
| 3.1.4 | `TA_LEM_00012_positive_mul` | El producto de dos enteros positivos es positivo. |
| 3.1.5 | `intNonzeroTA`, `mem_intNonzeroTA_iff` | Separación de los enteros distintos de cero. |
| 3.1.6 | `ratDomain`, `mem_ratDomain_iff` | Producto cartesiano de los enteros por los enteros no nulos. |
| 3.1.7 | `natMulGraph`, `IntMul`, `RatMul` | La notación de cuadrado se expresa usando el mismo elemento como ambos argumentos. |
| 3.2.1 | `ratRel`, `ratRel_pairs_iff`, `IntProductEq` | Para los pares válidos `(a,b)` y `(c,d)`, `IntProductEq a d b c` expresa que `ad` y `bc` tienen un valor común. |
| 3.2.2 | `TA_PRO_00051_ratRel_equivalence` | Reflexividad, simetría y transitividad en `ratDomain`. |
| 3.2.3 | `TA_PRO_00052_rational_quotient` | Existencia del cociente conjuntista. La auditoría comprueba por igualdad definicional que `rationalsTA = quotientSet ratDomain ratRel`. |
| 3.2.4 | `rationalsTA`, `mem_rationalsTA_iff` | Pertenecer al cociente equivale a ser la clase de algún representante del dominio. |
| 3.2.5 | `ratClass`, `mem_ratClass`, `ratClass_mem_rationalsTA` | La fracción designa una clase completa por separación. Para `q ∈ ratClass p`, Lean emplea `ratRel p q`. La simetría en el dominio da la orientación inversa del manuscrito. |
| 3.2.6 | `TA_PRO_00053_ratClass_eq_iff`, `TA_PRO_00053_ratClass_pairs_eq_iff` | La igualdad de las clases de dos pares válidos equivale a `ratRel` y, por coordenadas, a `ad = bc`. Basta la no nulidad de los denominadores. |

## §§3.3–3.6 · Operaciones, incrustación entera y cuerpo

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.3.1 | `ratRepAdd`, `ratRepAdd_pairs`, `ratRepAdd_exists_unique` | La suma de `(a,b)` y `(c,d)` da el único par `(ad + bc,bd)`. La no nulidad de `b` y `d` garantiza la de `bd`. |
| 3.3.2 | `TA_PRO_00054_ratRepAdd_well_defined` | Al sustituir los dos sumandos por pares equivalentes se obtienen sumas relacionadas por `ratRel`. |
| 3.3.3 | `ratAddGraph_isFunc`, `ratAddGraph_classes_value_iff`, `ratAdd_triple_exists_unique` | El grafo histórico da el único triple total con la fórmula de clase. |
| 3.3.4 | `ratZero`, `ratZero_mem_rationalsTA` | Clase de `(intZero, intOne)`. |
| 3.3.5 | `ratRepNeg`, `ratRepNeg_exists_unique` | Cambia el numerador a su opuesto entero y conserva el denominador. |
| 3.3.6 | `TA_PRO_00055_ratRepNeg_well_defined` | La sustitución de un representante por otro equivalente conserva la clase del opuesto. |
| 3.3.7 | `ratNegGraph_isFunc`, `ratNegGraph_classes_value_iff`, `ratNeg_triple_exists_unique` | El grafo histórico da el único triple total que envía cada clase a la clase de su opuesto. |
| 3.3.8 | `TA_PRO_00056_additive_group_laws` | Asociatividad, conmutatividad, neutro y opuesto aditivo. |
| 3.3.9 | `RatSub`, `TA_DEF_00056_ratSub_iff`, `ratSub_exists`, `RatSub_unique` | Sustracción por suma con el opuesto, con resultado total y único. |
| 3.4.1 | `ratRepMul`, `ratRepMul_pairs`, `ratRepMul_exists_unique` | Producto coordenada a coordenada, total y unívoco sobre los representantes válidos. |
| 3.4.2 | `TA_PRO_00057_ratRepMul_well_defined` | Al sustituir ambos factores por pares equivalentes se obtienen productos relacionados por `ratRel`. |
| 3.4.3 | `ratMulGraph_isFunc`, `ratMulGraph_classes_value_iff`, `ratMul_triple_exists_unique` | El grafo histórico da el único triple total con la fórmula de clase. |
| 3.4.4 | `ratOne`, `ratOne_mem_rationalsTA` | Clase de `(intOne, intOne)`. |
| 3.4.5 | `TA_PRO_00058_mul_distrib_laws` | Asociatividad, conmutatividad, unidad y distributividad por ambos lados. |
| 3.4.6 | `TA_PRO_00059_ratZero_ne_one` | Cero y uno son clases distintas. |
| 3.5.1 | `ratEmbedGraph`, `ratEmbedTriple`, `ratEmbedTriple_isFunction`, `ratEmbedTriple_value_iff` | Triple con dominio entero, codominio racional y valor `ratClass (ZFSet.pair a intOne)` en cada entero `a`. |
| 3.5.2 | `ratEmbedTriple_injective`, `ratEmbedTriple_zero`, `ratEmbedTriple_one`, `ratEmbedTriple_add`, `ratEmbedTriple_mul`, `ratEmbedTriple_neg` | Inyectividad y preservación de cero, uno, suma, producto y opuesto por el mismo triple. |
| 3.5.3 | `integersTA`, `rationalsTA`, `ratEmbedTriple` | Observación de la edición pública, párrafo final de 3.5.2 en el manuscrito. Se usa la incrustación para pasar de un sistema al otro. La convención deja abierta cualquier cuestión sobre inclusión literal de portadores. |
| 3.6.1 | `TA_PRO_00061_ratClass_eq_zero_iff` | La clase de un representante válido es cero exactamente cuando su numerador es cero. |
| 3.6.2 | `ratNonzeroTA`, `mem_ratNonzeroTA_iff` | Separación de los racionales distintos de cero. |
| 3.6.3 | `TA_PRO_00062_ratRepInv_well_defined`, `ratInvGraph_isFunc`, `ratInv_triple_exists_unique` | Intercambiar las coordenadas respeta la equivalencia cuando ambas son no nulas. Existe un único triple de los racionales no nulos en sí mismos con esta regla. |
| 3.6.4 | `RatInv`, `ratInvGraph_classes` | El recíproco de la clase de `(a,b)` es la clase de `(b,a)` si ambos términos son no nulos. |
| 3.6.5 | `TA_PRO_00063_inverse_law`, `exists_inverse_of_mem_ratNonzeroTA` | El recíproco existe y da uno al multiplicar por cualquiera de los dos lados. |
| 3.6.6 | `TA_DEF_00061_ratDiv_iff`, `ratDiv_exists`, `RatDiv_unique`, `ratDiv_embedded_ints` | `RatDiv x y z` expresa que `z` es el producto de `x` por un inverso de `y`. Existe un único resultado para `x` racional, incluso cero, e `y` racional no nulo. Si `x` e `y` son las imágenes de los enteros `a` y `b` con `b ≠ 0`, entonces `y` es no nulo y el resultado es la clase de `(a,b)`. |
| 3.6.7 | `TA_THM_00028_field_package` | Convención terminológica. Se aplica a las leyes de anillo conmutativo, la distinción de las unidades y la existencia de inversos para los elementos no nulos. |
| 3.6.8 | `TA_THM_00028_field_package` | El paquete reúne las leyes aditivas y multiplicativas, ambas distributividades, `ratZero ≠ ratOne` y la existencia de un inverso bilateral no nulo para cada racional no nulo. |
| 3.6.9 | `TA_COR_00007_no_zero_divisors` | Si un producto racional es cero, alguno de sus factores es cero. |

Los lemas de unicidad de triples reutilizan los grafos históricos. Para probar unicidad extensional, cada entrada aporta localmente representantes y una salida determinada por la fórmula. La independencia al cambiar de representantes ya está demostrada para cada operación histórica. No se elige un representante por clase.

## §§3.7–3.8 · Orden, incrustación natural y propiedad arquimediana

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.7.1 | `TA_LEM_00013_positive_denominator`, `rat_positive_denominator` | El primer lema obtiene un código `n : Nat` distinto de cero. El segundo da el testigo en `omegaTA` y el valor positivo de `intEmbedTriple` que sirve de denominador. |
| 3.7.2 | `TA_LEM_00014_cross_comparison_well_defined` | Si se mantienen ambas clases y los cuatro denominadores son positivos, entonces `ad ≤ bc` equivale a `a'd' ≤ b'c'`. |
| 3.7.3 | `RatLEWitness`, `ratOrderRel`, `RatLE`, `RatLE_iff_witness` | La relación exige pertenencia de ambas clases a `rationalsTA` y testigos con denominadores positivos para `ad ≤ bc`. |
| 3.7.4 | `TA_PRO_00064_ratLE_classes_iff` | Para cualquier elección de representantes con `b,d > 0` y valores de los productos `ad` y `bc`, el orden de las clases equivale a `ad ≤ bc`. |
| 3.7.5 | `TA_THM_00029_total_order` | Reflexividad, antisimetría, transitividad y totalidad sobre los racionales. |
| 3.7.6 | `TA_PRO_00172_rat_trichotomy`, `RatComparisonHolds`, `exists_fractionCodes_of_mem`, `FractionCodes`, `normalizeDenominator_pos`, `normalizeDenominator_class`, `compareRatCodes`, `TA_PRO_00172_compare_codes_spec`, `compareRatCodes_congr`, `compareRatCodes_respects_ratRel` | En las clases existe una única alternativa correcta. Para dos códigos dados, la comparación devuelve esa alternativa y la conserva al cambiar ambos representantes. |
| 3.7.7 | `RatLT`, `TA_COR_00009_ratLT_classes_iff` | Para representantes con `b,d > 0`, el orden estricto de las clases equivale a `ad < bc`. |
| 3.7.8 | `TA_PRO_00065_order_compatibility` | `x ≤ y` implica `x + z ≤ y + z`. Si además `0 ≤ z`, implica `xz ≤ yz`. |
| 3.7.9 | `TA_PRO_00066_ratEmbed_order_iff`, `ratEmbedTriple_le_iff` | Preservación y reflexión del orden por el triple de 3.5.1. |
| 3.7.10 | `TA_LEM_00015_positivity_strict_scaling` | El producto de dos positivos es positivo, el inverso de un positivo es positivo y `x < y` con `0 < z` implica `xz < yz`. |
| 3.8.1 | `natEmbeddingFunction`, `TA_DEF_00063_natEmbeddingFunction_isTriple`, `natRatEmbed_eq_compose`, `natRatEmbed_value_iff` | El triple histórico es igual a `composeTriple omegaTA integersTA rationalsTA ratEmbedTriple intEmbedTriple`. |
| 3.8.2 | `natRatEmbed_injective`, `natRatEmbed_zero`, `natRatEmbed_one`, `natRatEmbed_add`, `natRatEmbed_mul`, `natRatEmbed_le_iff` | Inyectividad, preservación de cero, uno, suma y producto, y preservación y reflexión del orden. |
| 3.8.3 | `TA_THM_00030_rational_density`, `TA_THM_00034_rational_density`, `rational_midpoint_exists` | Dadas dos clases con `x < y`, existe una clase `m` con `x < m < y`. Las pruebas usan testigos diferentes. |
| 3.8.4 | `RationalArchimedean` | Cada racional queda estrictamente por debajo de algún valor del triple natural. |
| 3.8.5 | `TA_THM_00031_rational_archimedean_graph`, `rational_archimedean` | El primer teorema da un natural de `omegaTA` y su imagen en el grafo. El segundo expresa la misma desigualdad estricta con `FunctionValue`. |

### Comparación de clases y comparación de códigos

En 3.7.6 la tricotomía abstracta afirma `∃! o : Ordering, RatComparisonHolds x y o` para `x,y ∈ rationalsTA`. Las tres salidas `.lt`, `.eq` y `.gt` corresponden respectivamente a `x < y`, `x = y` e `y < x`. El lema `exists_fractionCodes_of_mem` da existencia de un código en una proposición. El [comparador ejecutable](../TratadoAnalisis/Rationals/ExecutableTrichotomy.lean) recibe los códigos como datos.

Cada `FractionCodes` contiene dos pares de naturales, uno por entero, y una prueba de que las dos coordenadas del denominador son distintas. Si el denominador es negativo, `normalizeDenominator` permuta las coordenadas del numerador y también las del denominador. Así se cambian ambos signos, se conserva la clase y el denominador queda positivo. Con estos datos, `compareRatCodes` compara los productos `ad` y `cb` mediante `compareIntCodes`. La conmutatividad entera identifica `cb` con el producto `bc` de 3.7.4 y 3.7.7.

La especificación caracteriza cada salida en ambos sentidos. Se pueden cambiar simultáneamente los dos nombres por igualdad de clases (`compareRatCodes_congr`) o por equivalencia de pares (`compareRatCodes_respects_ratRel`). En la [auditoría de tricotomía](../tests/RationalTrichotomyAudit.lean), `−2/3` y `1/4` dan `.lt`. Al sustituirlos por `4/(−6)` y `(−3)/(−12)`, el cálculo pasa de `−8 < 3` a `−48 < 18` y conserva `.lt`. La auditoría comprueba también la igualdad de los dos nombres del primer racional y la comparación inversa entre los nombres sustituidos.

### Incrustación natural y testigos de existencia

En 3.8.1, `composeTriple` recibe primero el triple exterior `ratEmbedTriple`. Al evaluar la composición en un natural se aplica primero `intEmbedTriple` y después `ratEmbedTriple`. La igualdad incluye dominio, codominio y grafo.

En 3.8.3, para `a/b < c/d` con `b,d > 0`, el manuscrito interpone la fracción `(a+c)/(b+d)`. La [prueba de Lean](../TratadoAnalisis/Rationals/Density.lean) interpone el punto medio `(x+y)/2`. El enunciado solo pide un testigo estrictamente intermedio. La declaración con número 00030 remite a la declaración histórica con número 00034, sin cambiar la numeración del manuscrito.

En 3.8.5, para un denominador positivo, sirve el natural uno si el numerador es cero o negativo. Si el numerador es la imagen del natural positivo `m`, sirve su sucesor. El testigo final pertenece a `omegaTA` en los tres casos.

## §3.9 · Incompletitud

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.9.1 | `natTwoTA`, `intTwoTA`, `ratTwoTA`, `natTwoTA_eq_succ_one`, `natTwoTA_add_one_one`, `natTwoTA_intEmbed`, `intTwoTA_ratEmbed` | El natural dos es el sucesor de uno y la suma de uno consigo mismo. Las incrustaciones determinan los otros dos numerales. |
| 3.9.2 | `EvenOmegaTA`, `OddOmegaTA`, `evenOmegaTA_iff_graph`, `oddOmegaTA_iff_graph` | Los predicados históricos de paridad con códigos equivalen a las fórmulas con testigos en `omegaTA` y valores de los grafos naturales. |
| 3.9.3 | `TA_LEM_00016_parity_dichotomy`, `omegaTA_parity_dichotomy` | El primer lema cuantifica sobre `Nat`. El segundo transporta la disyunción exclusiva a todo `omegaTA`. |
| 3.9.4 | `TA_LEM_00017_even_square_implies_even`, `omegaTA_even_square_implies_even` | El primer lema usa `Nat`. En el segundo, el cuadrado es el valor del grafo de producto en un natural conjuntista. |
| 3.9.5 | `TA_THM_00032_no_rational_square_two` | No existen un racional `q` y un valor de `RatMul q q` igual a `ratTwoTA`. La prueba usa descenso sobre códigos naturales. |
| 3.9.6 | `TA_LEM_00018_square_strict_mono_nonnegative` | Si `0 ≤ x < y` y se dan los valores de los dos cuadrados, el de `x` es estrictamente menor que el de `y`. |
| 3.9.7 | `sqrtTwoSet`, `TA_DEF_00066_mem_sqrtTwoSet_iff` | Separación de los racionales no negativos de cuadrado menor que dos. |
| 3.9.8 | `TA_PRO_00067_sqrtTwoSet_nonempty_bounded` | Uno pertenece al conjunto y dos es una cota superior. |
| 3.9.9 | `RatUpperBound`, `RatSupremum`, `TA_THM_00033_sqrtTwoSet_no_rational_supremum` | No existe un racional que sea a la vez cota superior de `sqrtTwoSet` y menor o igual que todas sus cotas superiores racionales. |

En 3.9.5, `square_fraction_cross_eq` reduce una supuesta raíz a la igualdad `m² = 2n²` con `m,n` naturales no nulos. La paridad de ambos permite descender a un denominador estrictamente menor. La inducción fuerte del manuscrito se expresa en Lean mediante `sqrtTwoWitness_descends` y `sqrtTwoWitness_wellFounded_empty`.

En 3.9.9, la pertenencia de uno obliga a que todo candidato `s` a supremo satisfaga `1 ≤ s`. El resultado 3.9.5 excluye `s² = 2`. Si `s² < 2`, se toma `h = (2−s²)/(2(s+1))` y se obtiene un elemento `s+h` del conjunto, mayor que `s`. Si `2 < s²`, se toma `h = (s²−2)/(2(s+1))` y se obtiene una cota superior `s−h` menor que `s`. La primera contradicción afecta a la condición de cota y la segunda a su minimalidad.

## Alcance y controles

§3.0 motiva la división. §§3.10–3.12 recapitulan los resultados, citan fuentes y preparan la construcción de los reales. Estos apartados no añaden fichas numeradas.

La [auditoría del capítulo](../tests/Chapter03Audit.lean) comprueba el cociente, la evaluación de la composición en el numeral dos, la compatibilidad de las dos notaciones de división y la exclusión de ambas paridades. El [verificador acumulativo](../scripts/check_release_v020.py) controla la elaboración estricta y las dependencias axiomáticas. Para la tricotomía exige que `FractionCodes`, `mulIntCodes`, `normalizeDenominator` y `compareRatCodes` estén libres de axiomas. Admite a lo sumo `propext` y `Quot.sound` en las declaraciones controladas del capítulo y de la tricotomía. El corte certificado de v0.2.0 conserva los 185 archivos y las 1230 huellas históricas.
