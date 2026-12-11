# Cotejo formal del capítulo 3 · Los números racionales

La referencia es la [edición pública del capítulo 3](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-3-los-numeros-racionales.html). Este cotejo comprende las 64 entradas numeradas de §§3.1–3.9. §§3.0 y 3.10–3.12 contienen la motivación, la recapitulación, las notas y la transición a los reales.

Las variables del tratado recorren conjuntos `ZFSet`: los naturales son elementos de `omegaTA`, los enteros son clases de diferencias formales y los racionales son clases completas de pares de enteros. Las tablas distinguen las correspondencias conjuntistas, las notaciones y convenciones, y el uso de códigos. Los nombres Lean se presentan sin sus espacios de nombres. Los módulos nuevos son [incrustaciones](../TratadoAnalisis/Rationals/Chapter03Embedding.lean), [operaciones y representantes](../TratadoAnalisis/Rationals/Chapter03Operations.lean) y [paridad](../TratadoAnalisis/Rationals/Chapter03Parity.lean).

## §§3.1–3.2 · Enteros preparatorios y cociente racional

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.1.1 | `TA_LEM_00009_intMul_cancel_left` | Cancelación por un factor entero no nulo. |
| 3.1.2 | `TA_LEM_00010_intLE_translation_iff` | La traslación entera preserva y refleja la comparación. |
| 3.1.3 | `TA_LEM_00011_intLE_mul_positive_iff` | El producto por un entero positivo preserva y refleja la comparación. |
| 3.1.4 | `TA_LEM_00012_positive_mul` | El producto de dos enteros positivos es positivo. |
| 3.1.5 | `intNonzeroTA`, `mem_intNonzeroTA_iff` | Separación de los enteros distintos de cero. |
| 3.1.6 | `ratDomain`, `mem_ratDomain_iff` | Producto cartesiano de los enteros por los enteros no nulos. |
| 3.1.7 | `natMulGraph`, `IntMul`, `RatMul` | La notación de cuadrado se expresa usando el mismo elemento como ambos argumentos. |
| 3.2.1 | `ratRel`, `ratRel_pairs_iff`, `IntProductEq` | Equivalencia por un valor común de los productos cruzados enteros. |
| 3.2.2 | `TA_PRO_00051_ratRel_equivalence` | Reflexividad, simetría y transitividad en `ratDomain`. |
| 3.2.3 | `TA_PRO_00052_rational_quotient` | Existencia del cociente conjuntista. La auditoría comprueba por igualdad definicional que `rationalsTA = quotientSet ratDomain ratRel`. |
| 3.2.4 | `rationalsTA`, `mem_rationalsTA_iff` | Pertenecer al cociente equivale a ser la clase de algún representante del dominio. |
| 3.2.5 | `ratClass`, `mem_ratClass`, `ratClass_mem_rationalsTA` | La fracción designa una clase completa por separación. |
| 3.2.6 | `TA_PRO_00053_ratClass_eq_iff`, `TA_PRO_00053_ratClass_pairs_eq_iff` | Igualdad de clases si y solo si se cumple la igualdad de productos cruzados. |

## §§3.3–3.6 · Operaciones, incrustación entera y cuerpo

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.3.1 | `ratRepAdd`, `ratRepAdd_pairs`, `ratRepAdd_exists_unique` | Regla de suma total y unívoca sobre representantes válidos, con denominador no nulo. |
| 3.3.2 | `TA_PRO_00054_ratRepAdd_well_defined` | Respeta el cambio de ambos representantes. |
| 3.3.3 | `ratAddGraph_isFunc`, `ratAddGraph_classes_value_iff`, `ratAdd_triple_exists_unique` | El grafo histórico da el único triple total con la fórmula de clase. |
| 3.3.4 | `ratZero`, `ratZero_mem_rationalsTA` | Clase de `(intZero, intOne)`. |
| 3.3.5 | `ratRepNeg`, `ratRepNeg_exists_unique` | Cambia el numerador a su opuesto entero y conserva el denominador. |
| 3.3.6 | `TA_PRO_00055_ratRepNeg_well_defined` | La sustitución de un representante por otro equivalente conserva la clase del opuesto. |
| 3.3.7 | `ratNegGraph_isFunc`, `ratNegGraph_classes_value_iff`, `ratNeg_triple_exists_unique` | El grafo histórico da el único triple total que envía cada clase a la clase de su opuesto. |
| 3.3.8 | `TA_PRO_00056_additive_group_laws` | Asociatividad, conmutatividad, neutro y opuesto aditivo. |
| 3.3.9 | `RatSub`, `TA_DEF_00056_ratSub_iff`, `ratSub_exists`, `RatSub_unique` | Sustracción por suma con el opuesto, con resultado total y único. |
| 3.4.1 | `ratRepMul`, `ratRepMul_pairs`, `ratRepMul_exists_unique` | Producto coordenada a coordenada, total y unívoco sobre los representantes válidos. |
| 3.4.2 | `TA_PRO_00057_ratRepMul_well_defined` | Respeta el cambio de ambos representantes. |
| 3.4.3 | `ratMulGraph_isFunc`, `ratMulGraph_classes_value_iff`, `ratMul_triple_exists_unique` | El grafo histórico da el único triple total con la fórmula de clase. |
| 3.4.4 | `ratOne`, `ratOne_mem_rationalsTA` | Clase de `(intOne, intOne)`. |
| 3.4.5 | `TA_PRO_00058_mul_distrib_laws` | Asociatividad, conmutatividad, unidad y distributividad por ambos lados. |
| 3.4.6 | `TA_PRO_00059_ratZero_ne_one` | Cero y uno son clases distintas. |
| 3.5.1 | `ratEmbedGraph`, `ratEmbedTriple`, `ratEmbedTriple_isFunction`, `ratEmbedTriple_value_iff` | Triple con dominio entero, codominio racional y valor `ratClass (ZFSet.pair a intOne)` en cada entero `a`. |
| 3.5.2 | `ratEmbedTriple_injective`, `ratEmbedTriple_zero`, `ratEmbedTriple_one`, `ratEmbedTriple_add`, `ratEmbedTriple_mul`, `ratEmbedTriple_neg` | Inyectividad y preservación de cero, uno, suma, producto y opuesto por el mismo triple. |
| 3.5.3 | `integersTA`, `rationalsTA`, `ratEmbedTriple` | Convención editorial. Las construcciones mantienen sus portadores y se relacionan por la incrustación. |
| 3.6.1 | `TA_PRO_00061_ratClass_eq_zero_iff` | La clase de un representante válido es cero exactamente cuando su numerador es cero. |
| 3.6.2 | `ratNonzeroTA`, `mem_ratNonzeroTA_iff` | Separación de los racionales distintos de cero. |
| 3.6.3 | `TA_PRO_00062_ratRepInv_well_defined`, `ratInvGraph_isFunc`, `ratInv_triple_exists_unique` | Intercambiar numerador y denominador es independiente de la representación. Hay un único triple entre no nulos con esa fórmula. |
| 3.6.4 | `RatInv`, `ratInvGraph_classes` | El recíproco de la clase de `(a,b)` es la clase de `(b,a)` si ambos términos son no nulos. |
| 3.6.5 | `TA_PRO_00063_inverse_law`, `exists_inverse_of_mem_ratNonzeroTA` | El recíproco existe y da uno al multiplicar por cualquiera de los dos lados. |
| 3.6.6 | `TA_DEF_00061_ratDiv_iff`, `ratDiv_exists`, `RatDiv_unique`, `ratDiv_embedded_ints` | División por producto con el recíproco. Dividir las imágenes de `a` y `b` recupera la clase de `(a,b)` cuando `b` es no nulo. |
| 3.6.7 | `TA_THM_00028_field_package` | La convención de cuerpo se lee en las cláusulas del paquete, sobre los grafos del tratado. |
| 3.6.8 | `TA_THM_00028_field_package` | Cuerpo sobre el cociente conjuntista. |
| 3.6.9 | `TA_COR_00007_no_zero_divisors` | Si un producto racional es cero, alguno de sus factores es cero. |

Los lemas de unicidad de triples reutilizan los grafos históricos. Para probar unicidad extensional, cada entrada aporta localmente representantes y una salida determinada por la fórmula. La independencia al cambiar de representantes ya está demostrada para cada operación histórica. No se elige un representante por clase.

## §§3.7–3.8 · Orden, incrustación natural y propiedad arquimediana

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.7.1 | `TA_LEM_00013_positive_denominator`, `rat_positive_denominator` | Toda clase tiene un representante cuyo denominador positivo es la imagen de un natural conjuntista no nulo por `intEmbedTriple`. |
| 3.7.2 | `TA_LEM_00014_cross_comparison_well_defined` | La comparación cruzada es independiente de los representantes con denominadores positivos. |
| 3.7.3 | `RatLEWitness`, `ratOrderRel`, `RatLE`, `RatLE_iff_witness` | El orden se define mediante representantes de denominador positivo y productos cruzados. |
| 3.7.4 | `TA_PRO_00064_ratLE_classes_iff` | Con dichos denominadores, la comparación de clases equivale a la comparación cruzada. |
| 3.7.5 | `TA_THM_00029_total_order` | Reflexividad, transitividad, antisimetría y totalidad. |
| 3.7.6 | `TA_PRO_00172_rat_trichotomy`, `compareRatCodes`, `TA_PRO_00172_compare_codes_spec`, `compareRatCodes_respects_ratRel`, `exists_fractionCodes_of_mem` | Tricotomía exclusiva sobre todas las clases. El algoritmo es ejecutable con representantes finitos y devuelve el mismo resultado al cambiarlos por otros equivalentes. |
| 3.7.7 | `RatLT`, `TA_COR_00009_ratLT_classes_iff` | Comparación estricta de clases por productos cruzados con denominadores positivos. |
| 3.7.8 | `TA_PRO_00065_order_compatibility` | Monotonía por traslación y por producto con un factor no negativo. |
| 3.7.9 | `TA_PRO_00066_ratEmbed_order_iff`, `ratEmbedTriple_le_iff` | Preservación y reflexión del orden por el triple de 3.5.1. |
| 3.7.10 | `TA_LEM_00015_positivity_strict_scaling` | Positividad del producto y del recíproco, y monotonía estricta al multiplicar por un positivo. |
| 3.8.1 | `natEmbeddingFunction`, `TA_DEF_00063_natEmbeddingFunction_isTriple`, `natRatEmbed_eq_compose`, `natRatEmbed_value_iff` | El triple histórico es igual a `composeTriple omegaTA integersTA rationalsTA ratEmbedTriple intEmbedTriple`. |
| 3.8.2 | `natRatEmbed_injective`, `natRatEmbed_zero`, `natRatEmbed_one`, `natRatEmbed_add`, `natRatEmbed_mul`, `natRatEmbed_le_iff` | Inyectividad, preservación de cero, uno, suma y producto, y preservación y reflexión del orden. |
| 3.8.3 | `TA_THM_00030_rational_density` | Entre dos clases estrictamente ordenadas existe otra clase. Lean usa el punto medio. El manuscrito usa la fracción obtenida sumando los numeradores y los denominadores. |
| 3.8.4 | `RationalArchimedean` | Cada racional queda estrictamente por debajo de algún valor del triple natural. |
| 3.8.5 | `TA_THM_00031_rational_archimedean_graph`, `rational_archimedean` | La propiedad se demuestra para toda clase y el testigo pertenece a `omegaTA`. |

## §3.9 · Incompletitud

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 3.9.1 | `natTwoTA`, `intTwoTA`, `ratTwoTA`, `natTwoTA_eq_succ_one`, `natTwoTA_add_one_one`, `natTwoTA_intEmbed`, `intTwoTA_ratEmbed` | El natural dos es el sucesor de uno y la suma de uno consigo mismo. Las incrustaciones determinan los otros dos numerales. |
| 3.9.2 | `EvenOmegaTA`, `OddOmegaTA`, `evenOmegaTA_iff_graph`, `oddOmegaTA_iff_graph` | Los predicados históricos de paridad con códigos equivalen a las fórmulas con testigos en `omegaTA` y valores de los grafos naturales. |
| 3.9.3 | `TA_LEM_00016_parity_dichotomy`, `omegaTA_parity_dichotomy` | El primer lema cuantifica sobre `Nat`. El segundo transporta la disyunción exclusiva a todo `omegaTA`. |
| 3.9.4 | `TA_LEM_00017_even_square_implies_even`, `omegaTA_even_square_implies_even` | El primer lema usa `Nat`. En el segundo, el cuadrado es el valor del grafo de producto en un natural conjuntista. |
| 3.9.5 | `TA_THM_00032_no_rational_square_two` | Ninguna clase racional tiene cuadrado igual a dos. La prueba usa internamente descenso sobre códigos naturales. |
| 3.9.6 | `TA_LEM_00018_square_strict_mono_nonnegative` | El cuadrado es estrictamente creciente entre racionales no negativos. |
| 3.9.7 | `sqrtTwoSet`, `TA_DEF_00066_mem_sqrtTwoSet_iff` | Separación de los racionales no negativos de cuadrado menor que dos. |
| 3.9.8 | `TA_PRO_00067_sqrtTwoSet_nonempty_bounded` | Uno pertenece al conjunto y dos es una cota superior. |
| 3.9.9 | `RatUpperBound`, `RatSupremum`, `TA_THM_00033_sqrtTwoSet_no_rational_supremum` | El conjunto no tiene supremo racional. La no vacuidad y la cota son las de 3.9.8. |

La [auditoría del capítulo](../tests/Chapter03Audit.lean) comprueba el cociente, la evaluación de la composición en el numeral dos, la compatibilidad de las dos notaciones de división y la exclusión de ambas paridades. El verificador acumulativo elabora los módulos y la auditoría con `warningAsError`. Solo admite `propext` y `Quot.sound` en las declaraciones nuevas, incluidos los lemas privados de los que dependen. El corte certificado conserva los 185 archivos y las 1230 huellas históricas.
