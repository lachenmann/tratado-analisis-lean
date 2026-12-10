# Cotejo formal del capítulo 2 · Los números enteros

La referencia es la [edición pública del capítulo 2](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-2-los-numeros-enteros.html).
Las variables de los enunciados sobre enteros recorren clases completas de
diferencias formales en `ZFSet`. Los códigos de tipo `Nat` son testigos
locales en las pruebas y entradas explícitas del algoritmo de tricotomía.
No se redefine el conjunto de enteros ni se identifica con `Int` de Lean.

## §§2.1–2.5 · Construcción, suma, sustracción y producto

| Entrada | Declaraciones | Correspondencia |
|---|---|---|
| 2.1.1 | `intDomain`, `intRel`, `intRel_pair_iff` | Las dos sumas cruzadas tienen un valor común en el grafo natural. |
| 2.1.2 | `TA_PRO_00036_intRel_equivalence` | Reflexividad, simetría y transitividad en el dominio de diferencias formales. |
| 2.2.1 | `integersTA`, `TA_PRO_00037_integer_quotient` | Separación de todas y solo las clases dentro de la potencia del dominio. La auditoría comprueba la igualdad definicional con `quotientSet intDomain intRel`. |
| 2.2.2 | `integersTA`, `mem_integersTA_iff` | Un entero es una clase y pertenecer al cociente equivale a poseer un representante del dominio. |
| 2.2.3 | `intClass`, `mem_intClass` | Clase completa por separación, no el par que la representa. |
| 2.2.4 | `TA_PRO_00038_intClass_eq_iff`, `intClass_eq_iff_cross_add` | La relación equivale a igualdad de clases. El puente explicita las dos sumas sobre el grafo original de naturales. |
| 2.3.1 | `TA_THM_00023_binary_quotient` | Existencia y unicidad del triple funcional sobre el producto de cocientes. |
| 2.3.2 | `intRepAdd`, `intRepAdd_exists_unique` | Suma coordenada a coordenada, con único representante de salida. |
| 2.3.3 | `TA_PRO_00039_intRepAdd_well_defined` | La suma respeta el cambio de ambos representantes. |
| 2.3.4 | `intAddGraph`, `mem_intAddGraph`, `intAddGraph_isFunc` | Suma total sobre clases. La auditoría de descenso coteja la identidad del triple histórico con el triple inducido. |
| 2.4.1 | `intZero`, `intZero_mem_integersTA` | Clase del par de ceros naturales. |
| 2.4.2 | `IntNegValue`, `intNegGraph` | El intercambio de coordenadas seguido de la proyección se evalúa sobre una clase. |
| 2.4.3 | `intRel_swap`, `TA_PRO_00040_intNeg_well_defined`, `intNeg_class_swap`, `intNegTriple_exists_unique` | Invariancia del intercambio y unicidad del triple que satisface la fórmula de clase, además de la unicidad puntual histórica. |
| 2.4.4 | `TA_PRO_00041_additive_group_laws` | Asociatividad, conmutatividad, neutro y opuesto con los grafos canónicos. |
| 2.4.5 | `IntSub`, `intSubGraph`, `mem_intSubGraph_iff`, `intSubGraph_isFunc` | Sumar el opuesto da una operación total sobre el producto de enteros. La regla coincide por definición con `Rationals.IntegerPrep.IntSubValue`. |
| 2.4.6 | `intAdd_equation_exists_unique`, `intAdd_equation_solution` | La única solución de `x + y = z` es el valor de `z - x`. La unicidad cuantifica sobre todas las soluciones sin exigirles de antemano esa fórmula. |
| 2.5.1 | `intRepMul`, `intRepMul_exists_unique` | Cuatro productos y dos sumas naturales determinan el representante `(ac+bd, ad+bc)`. |
| 2.5.2 | `TA_PRO_00043_intRepMul_well_defined` | El producto respeta el cambio de ambos representantes. |
| 2.5.3 | `intMulGraph`, `mem_intMulGraph`, `intMulGraph_isFunc` | Producto total sobre clases. La auditoría de descenso coteja la igualdad con el triple inducido. |
| 2.5.4 | `intOne`, `intOne_mem_integersTA` | Clase de la unidad natural y el cero natural. |

Los dos cotejos de descenso binario están en
[`tests/BinaryQuotientAudit.lean`](../tests/BinaryQuotientAudit.lean).
La unicidad del opuesto se demuestra por la fórmula sobre representantes y
la sobreyectividad de la presentación por clases, sin seleccionar un
representante para cada entero.

## §§2.6–2.9 · Anillo, incrustación, signo y orden

| Entrada | Declaraciones | Correspondencia |
|---|---|---|
| 2.6.1 | `TA_PRO_00044_mul_distrib_laws` | Leyes multiplicativas y ambas distributividades. |
| 2.6.2 | `TA_PRO_00041_additive_group_laws`, `TA_THM_00024_commutative_ring_package`, `TA_THM_00026_integral_domain_package` | Las convenciones se leen en las cláusulas de los paquetes. No se exige instalar una instancia algebraica de Mathlib. |
| 2.6.3 | `TA_THM_00024_commutative_ring_package` | Anillo conmutativo con unidad sobre los grafos. |
| 2.7.1 | `intEmbedGraph`, `intEmbedTriple`, `intEmbedTriple_isFunction`, `intEmbedTriple_value_iff` | El triple tiene dominio y codominio distintos. Su valor en `n` es la clase de `(n,∅)`. |
| 2.7.2 | `intEmbedTriple_injective`, `intEmbedTriple_zero`, `intEmbedTriple_one`, `intEmbedTriple_add`, `intEmbedTriple_mul` | Las cinco cláusulas usan el mismo triple funcional. Suma y producto se enuncian para valores de los grafos, no solo para entradas de tipo `Nat`. |
| 2.8.1 | `TA_THM_00025_sign_normal_form`, `int_sign_normal_form_graph` | Tres alternativas excluyentes. Cada forma no nula tiene un único testigo natural conjuntista, evaluado por la incrustación y, cuando corresponde, por el opuesto. |
| 2.8.2 | `TA_PRO_00046_zero_ne_one` | Cero y uno son clases distintas. |
| 2.8.3 | `TA_PRO_00047_no_zero_divisors` | Si el producto en el grafo es cero, se anula uno de los factores. |
| 2.8.4 | `TA_THM_00026_integral_domain_package` | Leyes de anillo, unidad no nula y ausencia de divisores de cero. |
| 2.9.1 | `IntLE`, `intOrderRel`, `mem_intOrderRel_iff` | Una diferencia natural incrustada es testigo de la comparación. |
| 2.9.2 | `TA_PRO_00048_intLE_natEncode_classes_iff`, `intLE_class_iff_cross_add` | Equivalencia entre el orden entero y el orden natural de las dos sumas en el grafo. |
| 2.9.3 | `TA_THM_00027_total_order` | Reflexividad, transitividad, antisimetría y totalidad. |
| 2.9.4 | `TA_PRO_00049_order_compatibility` | Monotonía de la traslación y del producto por un factor no negativo. |
| 2.9.5 | `TA_PRO_00050_embedding_order_iff`, `intEmbedTriple_le_iff` | Preservación y reflexión del orden por el mismo triple de 2.7.1. |
| 2.9.6 | `TA_COR_00006_int_trichotomy`, `compareIntCodes`, `TA_COR_00006_compare_codes_spec`, `compareIntCodes_respects_intRel` | Tres alternativas excluyentes. Se puede ejecutar la comparación si se suministran los códigos de los representantes. El resultado no depende de cuáles se suministren. |

§2.0 motiva la construcción. §§2.10–13 recapitulan los resultados, explican
el método, citan fuentes y anuncian el paso a los racionales. No presentan
otros enunciados numerados. El cotejo cubre la edición pública, sin modificar
el manuscrito ni rehacer la cadena histórica de importaciones.

La [auditoría del capítulo](../tests/Chapter02Audit.lean) comprueba la
identidad del cociente con la construcción genérica, el acuerdo de la regla
de sustracción con la ya usada en racionales y ejemplos de la ecuación
aditiva y de la incrustación. El verificador acumulativo elabora los
módulos con `warningAsError` y admite solo `propext` y `Quot.sound`
en las declaraciones nuevas. El corte certificado de v0.2.0 no cambia.
