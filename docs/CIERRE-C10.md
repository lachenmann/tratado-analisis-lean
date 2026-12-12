# Cotejo formal del capítulo 10 · Completitud del cuerpo de Cauchy

La [edición pública](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-10-completitud-del-cuerpo-de-cauchy.html) contiene **36 entradas numeradas** en §§10.1–10.6, distribuidas en 3, 9, 5, 8, 9 y 2. La edición identifica los resultados por número y título, sin códigos `TA-…` para estas entradas. La base del cotejo es `7d7537ac547f8090da69e113b46abad62d8a8f3f`, integración del [capítulo 9](CIERRE-C09.md).

Se cuentan **15 correspondencias exactas, 19 puentes demostrados, una prueba alternativa y una notación**. Cuando también cambia la prueba, se da prioridad al puente y se detalla la diferencia. No quedan entradas parciales ni enunciados matemáticos pendientes. Las observaciones fundacionales y de computabilidad se tratan aparte.

Los módulos de las tablas están en [TratadoAnalisis/Cauchy](../TratadoAnalisis/Cauchy). Los nombres se leen en `TratadoAnalisis.Cauchy`, con el subespacio homónimo del archivo para `Chapter10…`. Escribimos ω para `omegaTA`, R para `cauchyQuotientTA`, ℚ para `rationalsTA` e ι para `Chapter09Field.rationalEmbeddingFunction`. Una variable de tipo `CauchyQuotient` lleva su pertenencia a R. La hipótesis `em` es `∀ p : Prop, p ∨ ¬p`.

## §10.1 · Sucesiones internas

| Entrada | Módulo y declaración Lean | Estado, hipótesis y alcance |
|---|---|---|
| 10.1.1 | `InternalCauchy.lean` · `mem_cauchyRealSequences_iff`, `cauchyRealSequenceValue_exists_unique`, `IsCauchyInQuotient`, `CauchyRealTailWithin` | Exacta. El espacio consta de triples de ω en R. Para cada clase positiva existe un índice desde el cual dos términos cualesquiera distan menos que ella. El predicado incorpora la pertenencia al espacio y se define sin `em`. |
| 10.1.2 | `InternalCauchy.lean` · `rational_positive_scale_below` | Exacta. Para e > 0 en R, con `em` existe q > 0 en ℚ con 0 < ι(q) < e. Basta un representante local y la mitad de un margen de §9.8.6. |
| 10.1.3 | `InternalCauchy.lean` · `isCauchyInQuotient_iff_rational` | Exacta. Con `em`, s es de Cauchy si y solo si es una sucesión en R y cumple la condición para cada ι(q) con q racional positivo. El índice de la cola para la escala menor sirve para la mayor. |

**Valor absoluto.** `Chapter10Absolute.lean` identifica mediante `absoluteValue_iff` el máximo de x y −x de `CauchyQuotient.IsAbsoluteValue` con el predicado de §4.2.1 sobre `CauchyAdd` y `CauchyLE`. `absoluteValueFunction_value_iff` traduce la evaluación sin tercero excluido. La totalidad de R en R, `absoluteValueFunction_isFunction em`, usa `CauchyQuotient.absoluteValue_exists_unique`.

## §10.2 · Enumeración y selección simultánea

| Entrada | Módulo y declaración Lean | Estado, hipótesis y alcance |
|---|---|---|
| 10.2.1 | `RationalEnumeration.lean` · `pairCode`. `Chapter10Enumeration.lean` · `pairCodeFunction_value_iff` | Puente demostrado. En ω × ω el triple lleva (a,b) al código (a+b)²+a, transportado mediante `natEncode`. |
| 10.2.2 | `RationalEnumeration.lean` · `pairCode_injective`. `Chapter10Enumeration.lean` · `pairCodeFunction_injective` | Puente demostrado. `InjectiveTriple naturalPairs omegaTA pairCodeFunction`. Las franjas de sumas distintas son disjuntas. A suma fija el código determina ambas coordenadas. |
| 10.2.3 | `RationalEnumeration.lean` · `pairDecode`, `pairDecode_pairCode`, `pairDecode_default_of_not_code`. `Chapter10Enumeration.lean` · `pairDecodeFunction_value_iff`, `pairDecodeFunction_default` | Puente demostrado. El decodificador de ω en ω × ω busca en el cuadrado finito de lado n+1. Recupera el par en la imagen y devuelve (0,0) fuera de ella. |
| 10.2.4 | `RationalEnumeration.lean` · `pairDecode_surjective`. `Chapter10Enumeration.lean` · `pairDecodeFunction_surjective` | Puente demostrado. Para todo par del producto, su código es una preimagen. Se obtiene el triple sobreyectivo sin `em`. |
| 10.2.5 | `RationalEnumeration.lean` · `safeIntegerEnumeration_eq_of_zero`, `safeIntegerEnumeration_eq_of_nonzero`, `rationalEnumerationSequence_value_iff`. `Chapter10Enumeration.lean` · `integerEnumerationFunction_value_iff`, `safeIntegerEnumerationFunction_isFunction`, `safeIntegerEnumerationFunction_value_iff`, `rationalEnumerationCodes_spec` | Puente demostrado. El par decodificado da una clase entera. El denominador seguro reemplaza cero por uno y conserva los demás enteros. El evaluador de fracciones realiza el triple racional histórico. |
| 10.2.6 | `RationalEnumeration.lean` · `rationalEnumeration_surjective`. `Chapter10Enumeration.lean` · `integerEnumerationFunction_surjective`, `rationalEnumerationSequence_surjectiveTriple` | Puente demostrado. Cada racional tiene un índice en ω por codificación del numerador y del denominador no nulo. Se admiten repeticiones. |
| 10.2.7 | `RationalApproximants.lean` · `rational_approximation_exists`, `rationalApproximationWithin_of_tail` | Exacta. Para x ∈ R y η > 0 racional, con `em` existe q ∈ ℚ a distancia de x menor que ι(η) tras incrustarlo. Se usa un término de cola de un representante local. |
| 10.2.8 | `Chapter10Selector.lean` · `mem_admissibleIndices_iff`, `admissibleIndices_nonempty_iff`, `leastAdmissible_exists_unique`, `approximationFunction_isFunction`, `approximationFunction_at_minimum`, `approximationFunction_of_nonpositive` | Puente demostrado. I(x,η) se separa en ω incluyendo η > 0. Con `em`, para η positiva existe un único mínimo cuyo valor enumerado devuelve el triple R × ℚ → ℚ. Para η ≤ 0 devuelve cero. |
| 10.2.9 | `RationalApproximants.lean` · `rationalApproximation_correct`, `rationalApproximationSequence_mem`, `rationalApproximationSequence_value`, `rationalApproximationSequence_correct`. `Chapter10Selector.lean` · `approximationFunction_value_iff` | Exacta. Con `em`, para sucesiones s en R y t racional, la salida es una sucesión racional. En cada índice con tₙ > 0 el error es menor que ι(tₙ), lo que cubre el caso de todas las tolerancias positivas. |

**Selección sin elección numerable.** La sobreyectividad y 10.2.7 dan existencia puntual. `rationalApproximation_at_least_index` usa el buen orden con `em` para un predicado proposicional. El triple empaqueta `rationalApproximationGraph` y el término correspondiente es único. La sucesión aplica el mismo selector término a término, sin elegir simultáneamente representantes de las clases.

## §§10.3–10.4 · Diagonal, límite y completitud secuencial

| Entrada | Módulo y declaración Lean | Estado, hipótesis y alcance |
|---|---|---|
| 10.3.1 | `RationalScale.lean` · `rationalScale_denominator_add`, `rationalScale_inverse`, `rationalScaleSequence_mem`, `rationalScaleSequence_value_iff` | Exacta. El triple de ω en ℚ toma en `natEncode n` el valor `rationalScale n`, inverso de la suma del numeral racional de n y uno. |
| 10.3.2 | `RationalScale.lean` · `rationalScaleSequence_positive`, `rationalScale_eventually_lt`, `rationalScaleSequence_converges_zero` | Exacta. Cada λₙ es positivo y `RationalConverges rationalScaleSequence ratZero`. La arquimedianidad de ℚ aplicada a ε⁻¹ proporciona la cola para ε > 0. |
| 10.3.3 | `Diagonal.lean` · `rationalEmbedding_abs` | Exacta. Para q, a ∈ ℚ con `RatAbs q a`, la imagen de a satisface `IsAbsoluteValue` para la imagen de q. Se transportan las condiciones del máximo sin `em`. |
| 10.3.4 | `Diagonal.lean` · `diagC_mem`, `diagC_value_iff`. `Chapter10Diagonal.lean` · `diagCFunction_isFunction`, `diagCFunction_value_iff` | Puente demostrado. Con `em`, el triple `diagCFunction em` va de `cauchyRealSequences` a `rationalSequences`. Para toda s de ese dominio devuelve `diagC em s`, cuyo término n aplica el selector a sₙ y λₙ. |
| 10.3.5 | `Diagonal.lean` · `diagC_approximation`, `diagC_mem_cauchySequences`. `Chapter10Diagonal.lean` · `diagCFunction_cauchy` | Exacta. Con `em`, el error de cada término es menor que la imagen de λₙ para toda sucesión exterior. Si `IsCauchyInQuotient s`, la salida pertenece a `cauchySequences` por la estimación de tres tramos con ε/3. |
| 10.4.1 | `Convergence.lean` · `ConvergesWithin`, `ConvergesInQuotient` | Exacta. Para L en el cociente, s pertenece al espacio de sucesiones y para cada tolerancia positiva del cuerpo existe una cola en que la distancia de sₙ a L es estrictamente menor. |
| 10.4.2 | `Convergence.lean` · `ConvergesInQuotient s L` | Notación. Este predicado expresa sₙ →₍C₎ L. |
| 10.4.3 | `Convergence.lean` · `convergesInQuotient_iff_rational` | Exacta. Con `em`, para s en el espacio de sucesiones y L en el cociente basta y es necesario usar las imágenes de los racionales positivos como tolerancias. Al ampliar la tolerancia se conserva el índice de cola. |
| 10.4.4 | `Convergence.lean` · `convergesInQuotient_unique` | Mismo enunciado con prueba alternativa. Con `em`, si s converge a L y a M, entonces L = M. Lean excluye ambos órdenes estrictos tomando la mitad de un racional positivo bajo la separación. El texto divide la distancia entre límites por dos en el propio cuerpo. |
| 10.4.5 | `SequentialCompleteness.lean` · `representative_eventual_close`, `embeddedRationalSequence_converges`. `Chapter10Diagonal.lean` · `embeddedRationalSequence_eq_compose` | Puente demostrado. Para q racional de Cauchy, la composición de q con `rationalEmbeddingFunction` coincide como triple con `embeddedRationalSequence q.val`. Con `em` converge a `CauchyQuotient.ofSequence q` por la cota de cola a precisión ε/2. |
| 10.4.6 | `SequentialCompleteness.lean` · `converges_to_diagCClass`, `diagCClass_unique`. `Chapter10Diagonal.lean` · `limitFunction_isFunction`, `limitFunction_value_iff`, `limitFunction_diagCClass` | Exacta. Con `em` y `hs : IsCauchyInQuotient s`, s converge a `diagCClass em hs` y todo límite coincide con esa clase. Además, el triple de las sucesiones internas de Cauchy al cociente devuelve esa clase. |
| 10.4.7 | `SequentialCompleteness.lean` · `CauchySequentialComplete` | Exacta. Para toda s con `IsCauchyInQuotient s` existe L en el cociente tal que `ConvergesInQuotient s L`. |
| 10.4.8 | `SequentialCompleteness.lean` · `cauchy_sequentially_complete` | Exacta. Con `em`, se satisface `CauchySequentialComplete`. El testigo es la clase de la diagonal de 10.4.6, sin selección de una familia de representantes. |

## §10.5 · Del encajamiento a la propiedad del supremo

En 10.5.3–8 se escribe A ⊆ R, a ∈ A y b ∈ R cota superior de A. Los estados y las dos sucesiones existen para a y b arbitrarios de R. Las hipótesis sobre A, a y b intervienen en los invariantes. El paso de bisección y los resultados que lo usan reciben `em`.

| Entrada | Módulo y declaración Lean | Estado, hipótesis y alcance |
|---|---|---|
| 10.5.1 | `Archimedean.lean` · `rationalEmbedding_natNumeral`. `Chapter10Numerals.lean` · `numeral_value`, `numeral_embedding` | Puente demostrado. Para n ∈ ω, el numeral del grafo recursivo de §4.1.5 es el valor de ι aplicado al de `natEmbeddingFunction` en n. Inducción sobre el código, sin `em`. |
| 10.5.2 | `Archimedean.lean` · `cauchy_archimedean`, `cauchy_archimedean_set`. `Chapter10Numerals.lean` · `archimedean_graph` | Puente demostrado. Con `em`, todo x en R está bajo un numeral canónico. El texto usa recíprocos pequeños. Para x positivo Lean toma 0 < ι(q) < x⁻¹ y un natural mayor que q⁻¹. Para x ≤ 0 basta uno. |
| 10.5.3 | `BisectionCompletion.lean` · `supremumBisectStep`. `Chapter10Bisection.lean` · `bisectFunction_isFunction`, `bisectFunction_branches` | Puente demostrado. β sobre R × R devuelve (l,m) si el punto medio m es cota superior y (m,r) en otro caso. La función es total incluso si r < l. |
| 10.5.4 | `BisectionCompletion.lean` · `supremumBisectState`, `supremumLowerSequence_mem`, `supremumUpperSequence_mem`. `Chapter10Bisection.lean` · `recursion_value_iff`, `bisectPair_existsUnique` | Puente demostrado. Existe un único par de sucesiones de clases con estado inicial (a−1,b) y paso β. En cada `natEncode k` el grafo `globalRecursionGraph` de §1.3.7 recupera el estado de la recursión histórica sobre `Nat`. |
| 10.5.5 | `BisectionCompletion.lean` · `supremumBisect_invariants`, `supremumBisect_nested_step`, `supremumLower_monotone`, `supremumUpper_antitone`. `Chapter10Bisection.lean` · `strict_gap` | Puente demostrado. Solo el extremo derecho es cota superior. Esto convierte ≤ en < entre extremos. Para m ≤ n se tiene ℓₘ ≤ ℓₙ < rₙ ≤ rₘ. La anchura es positiva y se multiplica por `half`, inverso de dos por `two_mul_half`, en cada paso. |
| 10.5.6 | `BisectionCompletion.lean` · `supremumBisect_width`, `supremumBisect_width_eventually_lt`. `Chapter10Bisection.lean` · `numeral_mul_width_le`, `width_eventually_positive_lt` | Puente demostrado. Para todo ε > 0 en R eventualmente 0 < δₙ < ε. Lean usa la fórmula geométrica y n+1 ≤ 2ⁿ. El lema auxiliar ν(n)δₙ ≤ δ₀ vale también para n = 0. |
| 10.5.7 | `NestedIntervals.lean` · `nested_lower_cauchy`, `nested_common_boundary`. `BisectionCompletion.lean` · `supremumBisect_common_boundary` | Exacta. Con a ∈ A y b cota superior, ambos extremos convergen a un mismo L. La completitud secuencial se aplica al extremo inferior y la anchura controla el superior. |
| 10.5.8 | `SupremumBoundary.lean` · `isUpperBound_of_converges`, `supremum_minimal_of_converges`, `isSupremum_of_common_boundary`. `BisectionCompletion.lean` · `supremum_exists_of_witnesses`, `cauchy_supremum_property`. `Chapter10Bisection.lean` · `supremum_of_ne_empty`, `supremum_unique` | Puente demostrado. Para A ⊆ R, A ≠ ∅ y una cota superior existente se prueba ∃! L, IsSupremum A L. El testigo de A se obtiene con `em`. La unicidad usa solo antisimetría. |
| 10.5.9 | `BisectionCompletion.lean` · `CauchyQuotient.complete_ordered_field_package`. `Chapter10Completion.lean` · `upperBound_iff`, `supremum_iff`, `supremumProperty_iff_positive`, `cauchyCompleteOrderedField` | Puente demostrado. Con `em` se obtiene `IsCompleteOrderedFieldFoundational` para R con las operaciones del capítulo 9. Para A ⊆ R la traducción de cotas y supremos entre ambas presentaciones prescinde de `em`. |

**Paso al supremo y política lógica.** Para la existencia con testigos se fijan una sola vez a y b. `conditionalClass` aplica tercero excluido a la proposición de que el punto medio sea cota. Si falla, β conserva el punto medio como nuevo extremo inferior, sin obtener otro elemento de A. La convergencia de los extremos superiores impide que un elemento de A sea mayor que L. Si una cota fuera menor que L, algún extremo inferior la superaría y sería cota por `isUpperBound_mono`, contradicción. La prueba editorial extrae un elemento de A en este último argumento.

El paso de un testigo a A ≠ ∅ es directo (`inhabited_implies_ne_empty`). El regreso usa `ne_empty_implies_inhabited em`. El cambio entre las formulaciones de la propiedad del supremo usa `supremum_iff_positive` en `Abstract/CompletenessEquivalences.lean`. El tercero excluido se explicita asimismo en el orden total, la existencia del valor absoluto, las separaciones estrictas, el mínimo proposicional y las pruebas clásicas de convergencia y unicidad del límite.

## §10.6 · Definición 4.8.2 y densidad

| Entrada | Módulo y declaración Lean | Estado, hipótesis y alcance |
|---|---|---|
| 10.6.1 | `OrderedCompletion.lean` · `IsCauchyOrderedCompletion`, `cauchy_ordered_completion`. `Chapter10Completion.lean` · `cauchy_rational_ordered_completion` | Puente demostrado. Con `em`, el cuerpo completo de 10.5.9 y `rationalEmbeddingFunction_orderedFieldTriple` de 9.10.4 verifican literalmente `IsRationalOrderedCompletion` sobre R, cero, unidad, `CauchyAdd`, `CauchyMul`, `CauchyLE` e ι. |
| 10.6.2 | `Density.lean` · `rationalEmbedding_dense`. `Chapter10Density.lean` · `cauchy_embedding_image_dense`, `cauchy_embedding_between` | Puente demostrado. Con `em`, la imagen `functionImage` de ℚ bajo ι es densa. Para x,y ∈ R con x < y se obtienen q ∈ ℚ y z = ι(q) por `FunctionValue`, con x < z < y. Se aplica §4.8.3 como en el texto. La prueba directa histórica aproxima el punto medio con error menor que la semianchura. |

El [capítulo 7](CIERRE-C07.md) ya proporciona `dedekind_rational_ordered_completion`. Ambas parejas satisfacen la [definición 4.8.2](CIERRE-C04.md) con sus portadores e incrustaciones originales. No se presupone un isomorfismo entre ellas.

## Diagonal efectiva y alcance computacional

La enumeración racional es ejecutable en `FractionCodes`. Para una clase arbitraria, 10.2.7 demuestra existencia proposicional. El mínimo de 10.2.8 requiere decidir proposiciones mediante `em` en la prueba. Ni el selector clásico ni la bisección sobre un subconjunto arbitrario aportan un programa uniforme. La unicidad extensional del supremo tampoco lo proporciona.

[Chapter10EffectiveDiagonal.lean](../TratadoAnalisis/Cauchy/Chapter10EffectiveDiagonal.lean) precisa las notas de §§10.3–4 con una escala alternativa. El dato `Approximates approx s` certifica un procedimiento uniforme que recibe n y un código de tolerancia positiva. `diagonalCodes` le pide un aproximante con error menor que 2⁻ⁿ. `diagonalCodes_spec` y `diagonal_error` verifican el evaluador y la cota sin requerir que s sea de Cauchy.

Para obtener un nombre de Cauchy del límite se suministran además `OuterModulus s mu` y `EvaluatesModulus outer mu`. La primera hipótesis incluye que s es una sucesión de clases y que mu es un triple de los racionales positivos en ω. `outer_cauchy` recupera el criterio interno. El módulo ejecutable es

```text
M(ε) = max(firstWidthIndex(ε/4), outer(ε/2)).
```

El primer índice del [capítulo 8](CIERRE-C08.md) garantiza dos errores estrictamente menores que ε/4. La oscilación exterior es menor que ε/2. `diagonalModulus_correct` prueba que la suma da una distancia menor que ε y que el módulo es una función conjuntista independiente del código de ε. `diagonalModulusCodes_spec` verifica su evaluación. `diagonal_same_limit` y `effective_limit` identifican la clase obtenida con la de la diagonal clásica de escala 1/(n+1) por unicidad del límite. No se exige igualdad de los términos.

La efectividad depende de que los evaluadores de entrada sean ejecutables. Las pruebas de corrección que emplean el orden de clases reciben `em`. No se extraen evaluadores de un `ZFSet`. Las observaciones sobre imposibilidad de decisiones uniformes son metamatemáticas y no constituyen una formalización de la teoría de la computabilidad.

## Independencia de Dedekind y control de regresión

La [auditoría](../tests/Chapter10Audit.lean) examina 353 raíces en tres grupos y recorre las constantes de tipos y cuerpos de las declaraciones locales alcanzables. Los 14 módulos históricos incluyen `Algebra`. La cadena de completitud pasa de la diagonal a `cauchy_sequentially_complete`, de ahí a `nested_common_boundary` y luego a la propiedad del supremo. Este grupo se comprueba sin dependencias de declaraciones de `Abstract` ni `Dedekind`.

Los ocho módulos complementarios anteriores a la aplicación de densidad admiten una lista explícita de interfaces generales, lemas de numerales y conversiones lógicas del capítulo 4. De los módulos de Dedekind solo se permiten los nueve predicados generales de `FieldPredicates` enumerados en la auditoría y las pruebas sobre ℚ `rationalAdd_group`, `rationals_field` y `rationals_orderedField` de `EmbeddingField`. Se inspeccionan también sus dependencias. La tercera pasada permite usar la densidad abstracta en `Chapter10Density` una vez demostrada la completación. Los imports transitivos alcanzan las cortaduras, pero las pruebas no usan su completitud, los reales de Mathlib ni resultados posteriores.

El [verificador acumulativo](../scripts/check_release_v020.py) conserva los controles históricos y exige las 86 declaraciones públicas de los nueve módulos nuevos. La consulta de axiomas abarca 98 declaraciones nuevas al incluir los auxiliares privados y generados. Solo aparecen `propext` y `Quot.sound` donde hay axiomas. Los controles históricos llamados C09 y C10 se mantienen separados de esta auditoría.

## Observaciones editoriales

- En 10.5.8 conviene escribir «fijemos un elemento» y «fijemos una cota superior». La unicidad demostrada es la del supremo. A y sus cotas pueden tener varios elementos.
- En 10.4.8, 10.6.1 y 10.6.2 se puede suprimir la repetición del tipo de resultado en las referencias automáticas.
- En las notas de 10.2.8 y 10.5.3 conviene precisar que la formulación extensional por sí sola no suministra un procedimiento uniforme de decisión. Esto distingue la decidibilidad algorítmica del uso proposicional de tercero excluido.
