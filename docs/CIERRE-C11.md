# Capítulo 11 · Dedekind y Cauchy

La [edición pública](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-11-dedekind-y-cauchy.html) contiene **27 entradas** en §§11.1–11.9. El recuento de los encabezados numerados da 4 + 1 + 2 + 5 + 2 + 1 + 7 + 1 + 4, incluida la notación 11.9.2. Se conservan los números y tipos de entrada publicados. Los identificadores `TA-…` se conservan en el original TA-0014 y quedan ocultos en la edición pública. Base del cotejo en `origin/main` tras [C10](CIERRE-C10.md) · `c5aff28677a8412aadc27ef143e500d05d039a09`.

El resultado central es [`canonical_isomorphism`](../TratadoAnalisis/Comparison/Isomorphism.lean). Reúne las dos completaciones de §4.8.2, el isomorfismo de cuerpos ordenados Φ de Cauchy a Dedekind y la igualdad de triples Φ ∘ ι_C = ι_D. La inversa envía α a la clase de su sucesión canónica de frontera. Se cuentan 17 correspondencias exactas, 8 puentes demostrados, una demostración alternativa y una notación. No hay entradas parciales ni pendientes matemáticos en este capítulo.

## Lectura de las firmas

Los módulos pertenecen a [TratadoAnalisis/Comparison](../TratadoAnalisis/Comparison) y comparten el espacio `TratadoAnalisis.Comparison`. Las filas abrevian las firmas con las convenciones siguientes.

- C y D designan los conjuntos `cauchyQuotientTA` y `dedekindCutsTA`. Las letras x, y recorren `CauchyQuotient`, a, b recorren `RationalCauchySequence`, α ∈ D y q, h ∈ ℚ. Cada subtipo lleva la prueba de pertenencia al portador original. [a] es `cauchyClass a`.
- Λ, π y Φ son los triples `lowerFunction`, `cauchyProjection` y `phiFunction`. Las evaluaciones se leen mediante `FunctionValue`. La expresión `phi x` es la traza como conjunto y `phiFunction_value_iff` identifica ese conjunto con el valor de Φ.
- `em` significa `∀ p : Prop, p ∨ ¬p`. Se indica cuando la afirmación requiere ese argumento en Lean. «Puente» indica un puente demostrado entre interfaces. «Alternativa» indica una demostración distinta del mismo enunciado. Se detalla la diferencia incluso cuando la clasificación principal es otra.

## §§11.1–11.3 · Del margen racional al cociente

| Entrada | Módulo y declaración | Enunciado e hipótesis | Estado y dependencias |
|---|---|---|---|
| Definición 11.1.1 | [Bounds](../TratadoAnalisis/Comparison/Bounds.lean) · `lower` | q ∈ L(a) si y solo si hay ε racional positivo y N ∈ ω tales que q + ε < aₙ para todo n ≥ N. | Exacta. `ZFSet.sep` sobre `rationalsTA`, con `NatLETA`, `SequenceValue`, `RatAdd` y `RatLT`. |
| Proposición 11.1.2 | [Lower](../TratadoAnalisis/Comparison/Lower.lean) · `mem_lower_iff_margin`, `mem_lower_iff` | Con `em`, q ∈ L(a) ↔ ι_C(q) < [a]. | Puente. La evaluación de la constante q da `EventualStrictMargin` sin `em`. Después se aplica `ofSequence_lt_iff_eventualStrictMargin` de §9.8.6. |
| Proposición 11.1.3 | Bounds · `lower_of_bounded`, `lower_mem` | L(a) ∈ D. Basta `RationalBounded`. | Exacta. Por `TA_THM_00060_cauchy_bounded`, con cota absoluta B se obtiene −B−1 como miembro con margen 1/2. Como testigo exterior basta B en lugar de B+1. La clausura inferior conserva el margen y su mitad permite subir estrictamente. Sin densidad ni `em`. |
| Definición 11.1.4 | Lower · `lowerFunction_isFunction`, `lowerFunction_value_iff` | Λ va de `cauchySequences` a D y Λ(a) = α ↔ α = L(a). | Exacta. Triple de la relación de igualdad con `lower`, total por 11.1.3. |
| Proposición 11.2.1 | [Trace](../TratadoAnalisis/Comparison/Trace.lean) · `lower_congr`. Descent · `lowerFunction_respects` | Con `em`, `CauchyEquivalent a b` implica L(a) = L(b). | Exacta. `ofSequence_eq_iff` y `phi_ofSequence` aplican 11.1.2 a la misma clase. Se obtiene la compatibilidad exigida por el descenso. |
| Definición 11.3.1 | [Descent](../TratadoAnalisis/Comparison/Descent.lean) · `phiFunction`, `phiFunction_isFunction`, `phiFunction_ofSequence`, `phiFunction_factor`, `phiFunction_existsUnique` | Con `em` existe un único triple C → D con Φ ∘ π = Λ. El grafo contiene ([a], L(a)) incluso sin `em`. | Puente. `cauchyProjection_eq_quotientProjection`, `cauchyEquivalenceOn`, `unaryQuotientLift` y `TA_THM_00005_unary_quotient`. |
| Proposición 11.3.2 | Descent · `eq_phiFunction_iff` | Con `em`, para todo triple funcional Ψ de C en D, Ψ = Φ ↔ ∀ a, Ψ([a]) = L(a). | Alternativa. `quotient_factor_iff_values` convierte el criterio puntual en factorización. Se aplica su unicidad en vez de volver a probar extensionalidad con un representante local. |

**Por qué hace falta el margen.** `margin_necessary` exhibe dos sucesiones equivalentes. Las anchuras de bisección son positivas y nulas por `bisectWidths_positive_null`. La constante cero representa la misma clase. El predicado `BelowEventually` en q = 0 vale solo para la primera, y 0 queda fuera de su verdadero lado inferior. El contraejemplo no requiere `em`.

**Proyección y traza.** Las igualdades `cauchyClass_eq_classOf` y `cauchyQuotientTA_eq_quotientSet` permiten comparar por sus valores la proyección histórica basada en `classFunction` y la general de cocientes. La traza se define por separación antes del descenso, usando solo el orden de C. Así se prueba la invariancia sin suponer que Φ ya sea funcional. Para una clase dada se puede abrir localmente el testigo de pertenencia al cociente. No se selecciona una familia de representantes.

## §§11.4–11.6 · Operaciones, orden e inyectividad

| Entrada | Módulo y declaración | Enunciado e hipótesis | Estado y dependencias |
|---|---|---|---|
| Lema 11.4.1 | Trace · `mem_phi_iff`. Descent · `phiFunction_value_iff` | q ∈ `phi x` ↔ ι_C(q) < x. Con `em`, Φ(x) = α ↔ α = `phi x`. | Puente. La primera equivalencia es separación. La segunda usa `phi_ofSequence` y unicidad de evaluación en 11.3.1. |
| Proposición 11.4.2 | [Addition](../TratadoAnalisis/Comparison/Addition.lean) · `phi_add` | Con `em`, Φ(x + y) = `dedAdd` de las imágenes. | Exacta. Por `trace_between` se interpola ι_C(p) entre ι_C(r) − y y x. Se toma q = r − p. La vuelta usa la suma racional y traslaciones estrictas. |
| Corolario 11.4.3 | Addition · `phi_zero`, `phi_neg` | Con `em`, Φ(0) = `dedZero` y Φ(−x) = `dedNeg` de Φ(x). | Exacta. Traza de cero por `rationalEmbedding_lt_iff`, luego 11.4.2 e inverso aditivo bilateral con cancelación de §6.3. |
| Lema 11.4.4 | [Positive](../TratadoAnalisis/Comparison/Positive.lean) · `phi_positiveMul`, `phi_positiveMul_value` | Con `em` y 0 < x, 0 < y, ambas imágenes pertenecen a `positiveCutsTA` y Φ(xy) = `dedPositiveMul` de ellas. | Exacta. `positiveMul_subset_phi_mul` y `phi_mul_subset_positiveMul` verifican las dos inclusiones con la traza, la densidad y la definición de §6.4. |
| Proposición 11.4.5 | [Multiplication](../TratadoAnalisis/Comparison/Multiplication.lean) · `phi_mul`, `phi_mul_value` | Con `em`, Φ(xy) = `dedMul` de las imágenes para todo x, y. | Exacta. Se separan x = 0 e y = 0 y los cuatro pares de signos. Se usan 11.4.3–4, las ramas de `TA_DEF_00096` y el grafo de `Chapter06Multiplicative`. |
| Proposición 11.5.1 | [Order](../TratadoAnalisis/Comparison/Order.lean) · `phi_lt_iff`, `phi_proper_subset_iff` | Con `em`, x < y ↔ `DedLT` de las imágenes ↔ Φ(x) ⊊ Φ(y). | Exacta. La densidad da un racional en la diferencia. La reflexión excluye y ≤ x por `phi_mono` y antisimetría de la inclusión, sin extraer un testigo de la diferencia. |
| Corolario 11.5.2 | Order · `phi_mono`, `phi_le_iff` | Con `em`, x ≤ y ↔ `DedLE` de las imágenes. | Exacta. La monotonía como inclusión se prueba sin `em`. La reflexión usa totalidad en C, 11.5.1 y antisimetría en D. |
| Proposición 11.6.1 | Order · `phi_eq_iff`, `phiFunction_injective` | Con `em`, Φ(x) = Φ(y) ↔ x = y e `InjectiveTriple` sobre Φ. | Puente. Antisimetría, 11.5.2 y `phiFunction_domain` para pasar de los valores tipados al grafo. |

**Testigos del producto.** Para z = ι_C(r) < xy, si r ≤ 0 se interpolan dos racionales positivos por debajo de x e y. Su producto supera z. Si r > 0, se interpola z·y⁻¹ < ι_C(p) < x y, después, z·ι_C(p)⁻¹ < ι_C(q) < y. La multiplicación por positivos da r < pq. El auxiliar `lower_factor` se aplica dos veces. La densidad usada por `trace_between` es `cauchy_embedding_between` de [§10.6](CIERRE-C10.md). Ninguna ley de §11.4 usa el orden de Φ de §11.5.

## §11.7 · Selección canónica y sobreyectividad

| Entrada | Módulo y declaración | Enunciado e hipótesis | Estado y dependencias |
|---|---|---|---|
| Definición 11.7.1 | [BoundarySelector](../TratadoAnalisis/Comparison/BoundarySelector.lean) · `boundaryIndices`, `leastBoundaryIndex_existsUnique`, `selD_isFunction`, `selD_value_iff`, `selD_nonpositive` | Con `em`, sel_D es un triple D × ℚ → ℚ. Para h > 0 devuelve e_ℚ(k) con k mínimo tal que e_ℚ(k) ∈ α y e_ℚ(k) + h ∉ α. Para h ≤ 0 devuelve 0. | Exacta. Separación en ω. `boundaryIndices_inhabited` combina `TA_LEM_00022_boundary_approximation` y `rationalEnumerationSequence_surjective`. Se usa `least_natural_index`. El criterio de evaluación y la rama cero no requieren `em`. |
| Proposición 11.7.2 | BoundarySelector · `selD_correct` | Si h > 0 y el grafo da q, entonces q ∈ α y q + h ∉ α. | Exacta. `AtBoundary` expresa la suma por `RatAdd`. Basta la pertenencia del mínimo y la unicidad del valor de la enumeración, sin `em`. |
| Definición 11.7.3 | BoundarySelector · `seqD`, `seqD_value_iff`, `seqD_boundary`, `seqDFunction_isFunction`, `seqDFunction_value_iff` | Con `em`, α ↦ seq_D(α) es un triple D → ℚ^ω con término n igual a sel_D(α, hₙ), donde hₙ = 1/(n+1). | Exacta. `rationalScaleSequence` de §10.3 y `selD`. Dados los valores, la condición de frontera se deduce sin `em`. |
| Proposición 11.7.4 | BoundarySelector · `seqD_mem_cauchySequences`, `seqDRestricted_isFunction`, `seqDRestricted_iff_seqDFunction` | Con `em`, seq_D(α) ∈ `cauchySequences`. La restricción del codominio conserva todos los valores. | Puente. `rationalScale_eventually_lt` y `member_lt_seqD_add` dan aₙ − ε < aₘ < aₙ + ε. Se usa el criterio equivalente de `TA_PRO_00113_cauchy_equivalences`. |
| Proposición 11.7.5 | [Surjectivity](../TratadoAnalisis/Comparison/Surjectivity.lean) · `cut_subset_lower_seqD`, `lower_seqD_subset_cut`, `lower_seqD_eq` | Con `em`, L(seq_D(α)) = α. | Exacta. Para q ∈ α se toma r mayor en α y ε = (r − q)/2. En la vuelta basta a_N ∈ α y clausura inferior. Ambas inclusiones prescinden de `em`, la segunda dada la totalidad de la sucesión que garantiza `seqD_mem em`. |
| Teorema 11.7.6 | Surjectivity · `phi_seqD`, `phiFunction_surjective` | Con `em`, Φ([seq_D(α)]) = α y `SurjectiveTriple C D Φ`. | Exacta. El testigo proviene de 11.7.4–5 y `phi_ofSequence`, con evaluación por `phiFunction_value_iff`. |
| Corolario 11.7.7 | [Isomorphism](../TratadoAnalisis/Comparison/Isomorphism.lean) · `phiFunction_bijective` | Con `em`, `BijectiveTriple C D Φ`. | Exacta. Conjunción de 11.6.1 y 11.7.6 en el mismo triple. |

## §§11.8–11.9 · Racionales, inversa e isomorfismo

| Entrada | Módulo y declaración | Enunciado e hipótesis | Estado y dependencias |
|---|---|---|---|
| Proposición 11.8.1 | [Rationals](../TratadoAnalisis/Comparison/Rationals.lean) · `phi_rational`, `phi_compose_rationalEmbedding`, `phi_one` | Con `em`, Φ(ι_C(q)) = ι_D(q), Φ ∘ ι_C = ι_D y Φ(1) = 1. | Puente. `rationalEmbedding_lt_iff`, `dedekindEmbedding_lt_iff` y `cut_mem_iff_dedekindEmbedding_lt` identifican la sección. Extensionalidad de `composeTriple`, sin usar §11.7. |
| Definición 11.9.1 | Isomorphism · `IsOrderedFieldIsomorphismTriple`, `isomorphism_iff_surjective` | Para dos cuerpos ordenados, el mismo triple debe cumplir `IsOrderedFieldEmbeddingTriple` y `BijectiveTriple`. Dada la incrustación basta la sobreyectividad y es necesaria. | Exacta. Predicados de [C04](CIERRE-C04.md) y `Foundations.FunctionInverse`, sin `em`. |
| Notación 11.9.2 | Isomorphism · `phiInverse`, `phiInverse_isTwoSided`, `phiInverse_existsUnique` | Con `em`, Φ⁻¹ es el único triple D → C con Φ⁻¹ ∘ Φ = id_C y Φ ∘ Φ⁻¹ = id_D. | Notación. Se nombra el grafo inverso de 11.7.7 mediante `inverseTriple`. `IsTwoSidedInverse` contiene las dos igualdades. Unicidad por `TA_THM_00004_bijective_iff_existsUnique_inverse`. |
| Proposición 11.9.3 | Isomorphism · `phiInverse_value_iff`, `phiInverse_eq_compose` | Con `em`, Φ⁻¹(α) = x ↔ x = [seq_D(α)]. Como triples, Φ⁻¹ = π ∘ `seqDRestricted`. | Puente. `inverseTriple_value_iff`, 11.7.6 y `cauchyProjection_value_iff`. El codominio intermedio es exactamente el dominio de π. |
| Teorema 11.9.4 | Isomorphism · `phiFunction_orderedFieldEmbedding`, `phiFunction_isomorphism`, `canonical_isomorphism` | Con `em`, C y D son completaciones ordenadas de ℚ, Φ es un isomorfismo de cuerpos ordenados y Φ ∘ ι_C = ι_D. | Puente. `cauchy_rational_ordered_completion` y `dedekind_rational_ordered_completion`, §§11.4–11.8 y los grafos originales de suma, producto y orden. |

## Alcance y control fundacional

El teorema final usa `CauchyAdd`, `CauchyMul`, `CauchyLE` y `rationalEmbeddingFunction` en C, y `CutAdd`, `CutMul`, `DedLE` y `dedekindEmbeddingFunction` en D. Se comparan dos portadores `ZFSet` mediante un triple funcional. Se conserva la independencia de las construcciones de [C07](CIERRE-C07.md) y [C10](CIERRE-C10.md). La unicidad aquí demostrada corresponde a la factorización y a la inversa de Φ. La unicidad de completaciones arbitrarias queda fuera del capítulo.

El tercero excluido se suministra explícitamente, en particular para pasar del orden estricto al margen, aplicar densidad y totalidad, distinguir los signos y garantizar la selección por mínimo. La regla única del selector permite definir su grafo simultáneamente para todas las precisiones sin elección numerable. La enumeración racional es ejecutable. Para una cortadura arbitraria, la condición de frontera carece aquí de un procedimiento uniforme de decisión. Tampoco se obtiene de una clase arbitraria un código de representante. El isomorfismo no decide igualdad ni convierte presentaciones arbitrarias mediante un algoritmo.

La [auditoría](../tests/Chapter11Audit.lean) prueba las dos composiciones identidad y la fórmula de la inversa, comprueba la firma final y recorre dependencias de tipos y cuerpos. Verifica que el teorema final alcance ambas completaciones, las leyes aritméticas y la recuperación de α. Ejecuta `#print axioms` por módulo sobre las declaraciones públicas, privadas y generadas, con lista permitida limitada a `propext` y `Quot.sound`. El [verificador acumulativo](../scripts/check_release_v020.py) exige el inventario rastreado, conserva las huellas históricas y rechaza importaciones retroactivas de la comparación. Para reproducirlo desde una revisión limpia se ejecutan estos comandos.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter11Audit.lean
lake env lean tests/CauchyPublicAPI.lean
python3 scripts/check_release_v020.py --regenerate-logs .verification/c11
git diff --check
```

## Observaciones sobre la edición pública del cotejo inicial

- En 11.7.1 conviene precisar que la unicidad del valor se refiere al índice mínimo para la enumeración fijada. Puede haber muchos racionales que satisfagan la condición de frontera.
- En 11.7.4 y 11.7.5 aparecen duplicaciones del tipo de referencia. Bastaría escribir «el Lema 6.1.1» y «la Definición 11.1.1».
- Para leer la composición de 11.9.3 como igualdad de triples resulta útil declarar la restricción del codominio de 11.7.3 tras demostrar 11.7.4.

Estas notas no modifican la edición pública.

## Correspondencia con la revisión editorial R01

La revisión de TA-0014 conserva las 27 entradas numeradas. Recupera la introducción como §11.0 y explica en §11.1 qué límite establece el lema 10.4.5. El ejemplo tras 11.1.1 corresponde a `margin_necessary` y compara las anchuras de bisección con la constante cero.

En 11.7.1 el mínimo es único para la enumeración fijada. La condición de frontera puede admitir varios racionales. En 11.7.5 basta un testigo mayor que el racional dado. Tras 11.7.4 se restringe el codominio de la sucesión de frontera mediante `seqDRestricted`. En 11.9.3, la igualdad de triples se obtiene de `phiInverse_eq_compose` y complementa la evaluación `phiInverse_value_iff`.

El teorema 11.9.4 (`TA-THM-00072`) conserva su correspondencia con `canonical_isomorphism`. La identidad con el transporte abstracto se estudia en el corolario 12.8.3. Este cotejo no anticipa su formalización.
