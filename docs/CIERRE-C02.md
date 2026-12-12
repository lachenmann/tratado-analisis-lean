# Cotejo formal del capítulo 2 · Los números enteros

Se cotejan las **35 entradas numeradas** de «Los números enteros» (`TA-0005`),
en el orden del manuscrito y con su numeración.
La [edición pública del capítulo 2](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-2-los-numeros-enteros.html)
recoge la misma numeración.

Las variables de los enunciados sobre enteros recorren clases completas de
diferencias formales en `ZFSet`. Los códigos de tipo `Nat` son testigos
locales en las pruebas y entradas explícitas del algoritmo de tricotomía.
No se redefine el conjunto de enteros ni se identifica con `Int` de Lean.

## §§2.1–2.5 · Construcción, suma, sustracción y producto

| Entrada | Declaraciones | Correspondencia |
|---|---|---|
| 2.1.1 | `intDomain`, `intRel`, `intRel_pair_iff` | Para `a,b,c,d ∈ omegaTA`, los pares `(a,b)` y `(c,d)` están relacionados si y solo si `a+d` y `b+c` tienen el mismo valor en `natAddGraph`. |
| 2.1.2 | `TA_PRO_00036_intRel_equivalence` | Reflexividad, simetría y transitividad en el dominio de diferencias formales. |
| 2.2.1 | `integersTA`, `TA_PRO_00037_integer_quotient` | Separación de todas y solo las clases dentro de la potencia del dominio. La auditoría comprueba la igualdad definicional con `quotientSet intDomain intRel`. |
| 2.2.2 | `integersTA`, `mem_integersTA_iff` | Un entero es una clase y pertenecer al cociente equivale a poseer un representante del dominio. |
| 2.2.3 | `intClass`, `mem_intClass` | Clase completa por separación, no el par que la representa. |
| 2.2.4 | `TA_PRO_00038_intClass_eq_iff`, `intClass_eq_iff_cross_add` | Para dos pares del dominio, sus clases coinciden si y solo si los pares están relacionados. Al desplegar las coordenadas se recupera `a+d = b+c`. |
| 2.3.1 | `TA_THM_00023_binary_quotient` | Dados una equivalencia en `A` y un triple funcional `ψ : A × A → B` compatible en ambos argumentos, existe un único triple de `(A/R) × (A/R)` en `B` que toma en cada par de clases el valor prescrito por `ψ`. |
| 2.3.2 | `intRepAdd`, `intRepAdd_exists_unique` | Para dos pares de entrada fijos hay un único par de salida en `intDomain`, dado por `(a+c,b+d)`. La unicidad se refiere al par que da la fórmula para esas entradas. |
| 2.3.3 | `TA_PRO_00039_intRepAdd_well_defined` | La suma respeta el cambio de ambos representantes. |
| 2.3.4 | `intAddGraph`, `mem_intAddGraph`, `intAddGraph_isFunc` | Suma total sobre clases. La auditoría de descenso coteja la identidad del triple histórico con el triple inducido. |
| 2.4.1 | `intZero`, `intZero_mem_integersTA` | Clase del par de ceros naturales. |
| 2.4.2 | `IntNegValue`, `intNegGraph`, `intNegGraph_isFunc` | La regla representa al entero de entrada por `(a,b)` y devuelve la clase de `(b,a)`. Se acredita la funcionalidad del grafo sobre `integersTA`. |
| 2.4.3 | `intRel_swap`, `TA_PRO_00040_intNeg_well_defined`, `intNeg_class_swap`, `intNegTriple_exists_unique` | Invariancia del intercambio y unicidad del triple que satisface la fórmula de clase, además de la unicidad puntual histórica. |
| 2.4.4 | `TA_PRO_00041_additive_group_laws` | Asociatividad, conmutatividad, neutro y opuesto con los grafos canónicos. |
| 2.4.5 | `IntSub`, `intSubGraph`, `mem_intSubGraph_iff`, `intSubGraph_isFunc` | Sumar el opuesto da una operación total sobre el producto de enteros. La regla coincide por definición con `Rationals.IntegerPrep.IntSubValue`. |
| 2.4.6 | `intAdd_equation_exists_unique`, `intSub_iff_add`, `intAdd_equation_solution` | Fijados los enteros `x,z`, existe un único entero `y` con `IntAdd x y z`. Para `y` entero, esta condición equivale a `IntSub z x y`, es decir, a que el grafo de la sustracción asigne `y` a `(z,x)`. |
| 2.5.1 | `intRepMul`, `intRepMul_exists_unique` | Cuatro productos y dos sumas naturales determinan el representante `(ac+bd, ad+bc)`. |
| 2.5.2 | `TA_PRO_00043_intRepMul_well_defined` | El producto respeta el cambio de ambos representantes. |
| 2.5.3 | `intMulGraph`, `mem_intMulGraph`, `intMulGraph_isFunc` | Producto total sobre clases. La auditoría de descenso coteja la igualdad con el triple inducido. |
| 2.5.4 | `intOne`, `intOne_mem_integersTA` | Clase de la unidad natural y el cero natural. |

En 2.3.3 y 2.5.2 se obtiene equivalencia de los pares de salida al cambiar
ambos pares de entrada por otros equivalentes. En particular, para el
producto se sustituye primero el factor izquierdo y después el derecho.
La transitividad permite reunir los dos cambios.

Para aplicar 2.3.1 se proyecta el par de salida a su clase. La
[auditoría de descenso binario](../tests/BinaryQuotientAudit.lean)
demuestra las igualdades de triples en `intAddGraph_is_quotient_lift` e
`intMulGraph_is_quotient_lift`. Ambas son declaraciones privadas de la auditoría.

La unicidad del opuesto se demuestra por la fórmula sobre representantes y
la sobreyectividad de la presentación por clases, sin seleccionar un
representante para cada entero.

## §§2.6–2.9 · Anillo, incrustación, signo y orden

| Entrada | Declaraciones | Correspondencia |
|---|---|---|
| 2.6.1 | `TA_PRO_00044_mul_distrib_laws` | Leyes multiplicativas y ambas distributividades. |
| 2.6.2 | `TA_PRO_00041_additive_group_laws`, `TA_THM_00024_commutative_ring_package`, `TA_THM_00026_integral_domain_package` | Las convenciones se leen en las cláusulas de los paquetes. No se exige instalar una instancia algebraica de Mathlib. |
| 2.6.3 | `TA_THM_00024_commutative_ring_package` | Anillo conmutativo con unidad sobre los grafos. |
| 2.7.1 | `intEmbedGraph`, `intEmbedTriple`, `intEmbedTriple_isFunction`, `intEmbedTriple_value_iff` | El triple tiene dominio `omegaTA` y codominio `integersTA`. La fórmula de evaluación equivale a `n ∈ omegaTA` y `z = intClass (ZFSet.pair n ∅)`. |
| 2.7.2 | `intEmbedTriple_injective`, `intEmbedTriple_zero`, `intEmbedTriple_one`, `intEmbedTriple_add`, `intEmbedTriple_mul` | Las cinco cláusulas usan el mismo triple funcional. Suma y producto se enuncian para valores de los grafos, no solo para entradas de tipo `Nat`. |
| 2.8.1 | `TA_THM_00025_sign_normal_form`, `IntPositiveWitness`, `IntNegativeWitness`, `int_sign_normal_form_graph` | El primer teorema usa códigos de tipo `Nat`. El segundo da tres alternativas excluyentes sobre el cociente. En cada caso no nulo hay un único natural conjuntista distinto de cero cuya imagen o cuyo opuesto es el entero dado. |
| 2.8.2 | `TA_PRO_00046_zero_ne_one` | Cero y uno son clases distintas. |
| 2.8.3 | `TA_PRO_00047_no_zero_divisors` | Si el producto en el grafo es cero, se anula al menos uno de los factores. La prueba considera los cuatro productos de formas no nulas. |
| 2.8.4 | `TA_THM_00024_commutative_ring_package`, `TA_THM_00026_integral_domain_package` | La primera declaración reúne las leyes de anillo conmutativo con unidad. La segunda aporta exactamente `intZero ≠ intOne` y la ausencia de divisores de cero. Juntas acreditan la convención de 2.6.2. |
| 2.9.1 | `IntLE`, `intOrderRel`, `mem_intOrderRel_iff` | Para `x,y ∈ integersTA`, se pide un natural `n` con imagen `e` en `intEmbedGraph` tal que `IntAdd x e y`. La relación se define sin recurrir al criterio de 2.9.2. |
| 2.9.2 | `TA_PRO_00048_intLE_natEncode_classes_iff`, `intLE_class_iff_cross_add` | Dados `a,b,c,d ∈ omegaTA` y los valores `s = a+d` y `t = c+b` en `natAddGraph`, el orden entre las clases de `(a,b)` y `(c,d)` equivale a `NatLETA s t`. |
| 2.9.3 | `TA_THM_00027_total_order` | Reflexividad, transitividad, antisimetría y totalidad. |
| 2.9.4 | `TA_PRO_00049_order_compatibility` | Si `x ≤ y`, se obtiene `x+z ≤ y+z` para cualquier entero `z`. Para `xz ≤ yz` se supone además `0 ≤ z`. |
| 2.9.5 | `TA_PRO_00050_embedding_order_iff`, `intEmbedTriple_le_iff` | Preservación y reflexión del orden por el mismo triple de 2.7.1. |
| 2.9.6 | `TA_COR_00006_int_trichotomy`, `compareIntCodes`, `TA_COR_00006_compare_codes_spec`, `compareIntCodes_congr`, `compareIntCodes_respects_intRel` | Tres alternativas excluyentes. Se puede ejecutar la comparación si se suministran los códigos de los representantes. El resultado no depende de cuáles se suministren. |

## §2.9.6 · Tricotomía y cálculo con representantes

En 2.2.4 la segunda suma es `b+c`. En 2.9.2 y en el comparador se escribe
`c+b`. El [módulo de tricotomía](../TratadoAnalisis/Integers/Trichotomy.lean)
usa la conmutatividad de la adición natural para pasar de una a otra.

Para enteros arbitrarios `x,y ∈ integersTA`, el corolario da
`∃! o : Ordering, IntComparisonHolds x y o`. Las salidas `.lt`, `.eq` y `.gt`
expresan, respectivamente, `x < y`, `x = y` e `y < x`. El orden estricto
combina el orden no estricto con la desigualdad. Los representantes
obtenidos en esta prueba se usan dentro de una proposición.

Para calcular se suministran dos pares `p = (a,b)` y `q = (c,d)` de tipo
`Nat × Nat`. El algoritmo llama a `compareNatCodes (a+d) (c+b)`.
Su especificación es una equivalencia para cada salida. Si se sustituyen
ambos pares por otros que representan las mismas clases, la especificación
sigue siendo verdadera para la misma salida. Esto prueba
`compareIntCodes_congr`. Con 2.2.4 se obtiene la versión cuyas hipótesis
son directamente las dos equivalencias `intRel` sobre los pares codificados.

La [auditoría de tricotomía](../tests/IntegerTrichotomyAudit.lean) comprueba
el cambio simultáneo de `(0,5), (1,3)` a `(3,8), (7,9)`. La comparación
pasa de `3 < 6` a `12 < 15` y conserva la salida `.lt`. También se verifica
la concordancia con el orden estricto empleado en la construcción de
los racionales. El algoritmo presupone los códigos de entrada y no extrae
representantes de clases arbitrarias.

## Alcance y controles

§2.0 motiva la construcción. §§2.10–2.13 recapitulan los resultados,
explican el método, citan fuentes y anuncian el paso a los racionales.
El ejemplo de §2.13 sobre la ecuación `(1 + 1)x = 1` motiva la ampliación
a los racionales. Queda fuera del inventario de resultados numerados.

La [auditoría del capítulo](../tests/Chapter02Audit.lean) comprueba la
identidad del cociente con la construcción genérica, el acuerdo de la regla
de sustracción con la ya usada en racionales y ejemplos de la ecuación
aditiva y de la incrustación. El verificador acumulativo elabora los
módulos con `warningAsError`, exige que `compareIntCodes` esté libre de
axiomas y admite a lo sumo `propext` y `Quot.sound` para las declaraciones
controladas en las auditorías del capítulo y de tricotomía. El corte
certificado de v0.2.0 se conserva.
