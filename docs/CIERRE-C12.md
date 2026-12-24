# Capítulo 12 · Unicidad

El capítulo prueba que **entre dos completaciones ordenadas de ℚ hay un único isomorfismo de cuerpos ordenados que conmuta con las incrustaciones racionales**. El [teorema 12.7.2](../TratadoAnalisis/Chapter12/Uniqueness.lean) conserva los predicados originales de §4.8.2 y §11.9.1. El [corolario 12.8.3](../TratadoAnalisis/Chapter12/Characterization.lean) recupera el isomorfismo explícito Φ del [capítulo 11](CIERRE-C11.md).

La [edición pública](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-12-unicidad.html) contiene **38 entradas numeradas** en §§12.1–12.8, distribuidas en 6 definiciones, 8 proposiciones, 11 teoremas, 8 corolarios y 5 lemas. Se usan los números de la edición. La introducción §12.0 y la convención de §12.9 enmarcan estos resultados.

```lean
import TratadoAnalisis.Chapter12.Characterization

open TratadoAnalisis.Chapter12
#check unique_completion_isomorphism
#check isomorphism_iff_transport
#check complete_field_characterization
#check phi_eq_transport
```

## Lectura de las firmas

- [Core](../TratadoAnalisis/Chapter12/Core.lean) agrupa en `OrderedFieldData` el conjunto, cero, uno, las relaciones de suma y producto, el orden y la prueba de `IsOrderedFieldFoundational`. Los dos cuerpos viven en el mismo universo de `ZFSet`. Un término de `El E` contiene un conjunto y su prueba de pertenencia a E. Los lemas `plus_spec` y `times_spec` conectan la notación aritmética con las relaciones originales.
- [Calculus](../TratadoAnalisis/Chapter12/Calculus.lean) proporciona el cálculo con esos valores. `uniqueOutput` recupera el único valor por unión de un conjunto unitario obtenido por separación. `descend` forma un grafo a partir de todas las presentaciones y demuestra su unicidad por extensionalidad. En los dos cocientes se prueba que las presentaciones cubren el dominio y que dan valores coherentes, sin seleccionar representantes.
- `Q` recoge los elementos de `rationalsTA`. La expresión `j E q` evalúa `rationalCopy E` y `move em e f x` evalúa `transport E F`. Los lemas `j_value` y `move_value` dan las respectivas pruebas de `FunctionValue`. Las abreviaturas `Complete` y `Completion` distinguen la propiedad del supremo y la completación con una incrustación dada.
- El argumento `em` expresa `∀ p : Prop, p ∨ ¬p`. Interviene en los resultados de arquimedianidad y densidad de §4, en comparaciones y en las aplicaciones a los modelos concretos. Cuando las firmas piden directamente `Dense E`, se obtiene de `Arch E` por `arch_dense` o de la completitud por `complete_dense`.

## §§12.1–12.3 · Copias canónicas y densidad

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 12.1.1 | [Integers](../TratadoAnalisis/Chapter12/Integers.lean) · `theta`, `theta_isFunction`, `theta_value`, `theta_numerals`, `num_spec` | El triple sobre pares de naturales devuelve la diferencia de los valores del grafo numeral de §4. |
| Proposición 12.1.2 | [Integers](../TratadoAnalisis/Chapter12/Integers.lean) · `theta_invariant`, `theta_respects` | Dos pares equivalentes por `intRel` tienen los mismos valores en el grafo de θ. |
| Definición 12.1.3 | [Integers](../TratadoAnalisis/Chapter12/Integers.lean) · `integerCopy`, `integer_isFunction`, `integer_factor`, `integer_unique`, `integer_code` | La evaluación de θ desciende al cociente entero. La fórmula en las clases determina el triple de manera única. |
| Proposición 12.1.4 | [Integers](../TratadoAnalisis/Chapter12/Integers.lean) · `integer_zero`, `integer_one`, `integer_add`, `integer_neg`, `integer_mul`, `integer_nat` | La copia conserva 0, 1, suma, opuesto y producto. En la imagen de `intEmbedGraph` recupera exactamente el numeral. |
| Teorema 12.1.5 | [Integers](../TratadoAnalisis/Chapter12/Integers.lean) · `integer_injective`, `integer_le`, `integer_lt` | La copia entera es inyectiva y preserva y refleja ambos órdenes. |
| Corolario 12.1.6 | [Integers](../TratadoAnalisis/Chapter12/Integers.lean) · `integer_prime`, `integer_image_subset_prime` | La imagen de ℤ bajo el triple entero está contenida en el subcuerpo primo. |
| Definición 12.2.1 | [Fractions](../TratadoAnalisis/Chapter12/Fractions.lean) · `denominator_ne`, `psi`, `psi_isFunction`, `psi_value` | La imagen del denominador es distinta de cero. El triple ψ evalúa cada representante por el producto con el recíproco, también con denominador negativo. |
| Proposición 12.2.2 | [Fractions](../TratadoAnalisis/Chapter12/Fractions.lean) · `fraction_clear`, `fraction_congr`, `psi_invariant`, `psi_respects` | La igualdad de productos cruzados da la misma evaluación en representantes relacionados por `ratRel`. |
| Definición 12.2.3 | [Fractions](../TratadoAnalisis/Chapter12/Fractions.lean) · `rationalCopy`, `rational_isFunction`, `rational_factor`, `rational_unique`, `rational_pair` | Descenso único de ψ al cociente racional, con su fórmula en cada clase. |
| Proposición 12.2.4 | [Fractions](../TratadoAnalisis/Chapter12/Fractions.lean) · `rational_zero`, `rational_one`, `rational_add`, `rational_mul`, `rational_integer` <br> [Embedding](../TratadoAnalisis/Chapter12/Embedding.lean) · `rational_neg`, `rational_inv` <br> [RationalUniqueness](../TratadoAnalisis/Chapter12/RationalUniqueness.lean) · `integer_rational_graph`, `j_integer` | La copia preserva 0, 1, suma, producto, opuesto y recíproco de cada racional no nulo. Se comprueba la compatibilidad con la inclusión entera del capítulo 3 y con la copia de §12.1. |
| Teorema 12.2.5 | [Fractions](../TratadoAnalisis/Chapter12/Fractions.lean) · `rational_le` <br> [Embedding](../TratadoAnalisis/Chapter12/Embedding.lean) · `j_lt`, `rational_embedding` | Incrustación de cuerpos ordenados en la firma de §4, con equivalencias de orden amplio y estricto. |
| Lema 12.2.6 | [Embedding](../TratadoAnalisis/Chapter12/Embedding.lean) · `rationalImage`, `rational_subfield` | La imagen de ℚ es un subcuerpo del destino. |
| Corolario 12.2.7 | [Embedding](../TratadoAnalisis/Chapter12/Embedding.lean) · `fraction_prime`, `rational_image_eq_prime` | Cada fracción pertenece al subcuerpo primo. La minimalidad de este último da la inclusión recíproca. |
| Teorema 12.2.8 | [RationalUniqueness](../TratadoAnalisis/Chapter12/RationalUniqueness.lean) · `embedding_eq_canonical`, `unique_rational_embedding` | Toda incrustación de ℚ coincide como triple con la canónica. Se prueba por inducción en los naturales y luego por diferencias y cocientes. |
| Corolario 12.2.9 | [RationalUniqueness](../TratadoAnalisis/Chapter12/RationalUniqueness.lean) · `completion_canonical` | La incrustación de cualquier completación es la canónica y su imagen es el subcuerpo primo. |
| Teorema 12.3.1 | [RationalUniqueness](../TratadoAnalisis/Chapter12/RationalUniqueness.lean) · `arch_image_dense`, `arch_dense` | En un cuerpo arquimediano, la densidad del subcuerpo primo da un racional cuya imagen está entre x e y siempre que x < y. |
| Corolario 12.3.2 | [RationalUniqueness](../TratadoAnalisis/Chapter12/RationalUniqueness.lean) · `complete_arch`, `complete_dense` | La completitud implica la propiedad arquimediana y, por tanto, la densidad racional. |

## §§12.4–12.5 · Trazas, transporte y orden

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Definición 12.4.1 | [Traces](../TratadoAnalisis/Chapter12/Traces.lean) · `lowerTrace`, `mem_trace`, `traceFunction_isFunction`, `traceFunction_value` | La traza de x contiene exactamente los racionales cuya imagen es menor que x. El triple toma valores en la potencia de ℚ. |
| Proposición 12.4.2 | [Traces](../TratadoAnalisis/Chapter12/Traces.lean) · `trace_cut`, `arch_trace_cut` | La densidad da las cuatro propiedades de una cortadura y, en particular, la pertenencia a `dedekindCutsTA` en el caso arquimediano. |
| Lema 12.4.3 | [Transport](../TratadoAnalisis/Chapter12/Transport.lean) · `traceImage`, `mem_traceImage`, `traceImage_bounds` | La imagen de la traza en F es no vacía y acotada superiormente. Basta densidad en el origen. |
| Definición 12.4.4 | [Transport](../TratadoAnalisis/Chapter12/Transport.lean) · `transport`, `transport_value_iff`, `transport_isFunction`, `move_value`, `move_sup` | El grafo exige que el valor sea el supremo de la imagen de la traza. La completitud garantiza la función y su evaluación. |
| Teorema 12.4.5 | [Transport](../TratadoAnalisis/Chapter12/Transport.lean) · `move_trace` | El transporte conserva la traza exactamente. Una cota racional prueba una dirección y un racional intermedio la otra. |
| Proposición 12.5.1 | [Traces](../TratadoAnalisis/Chapter12/Traces.lean) · `trace_le`, `trace_lt`, `trace_inj` | La inclusión de trazas caracteriza ≤ y la inclusión propia caracteriza <. La igualdad de trazas implica la igualdad de los elementos. |
| Teorema 12.5.2 | [Transport](../TratadoAnalisis/Chapter12/Transport.lean) · `move_le`, `move_lt`, `move_injective` | El transporte preserva y refleja ambos órdenes y es inyectivo. |
| Corolario 12.5.3 | [Transport](../TratadoAnalisis/Chapter12/Transport.lean) · `move_back`, `transport_compose`, `transport_two_sided`, `transport_bijective`, `transport_inverse` | Los transportes simétricos se componen en las identidades. El inverso del triple biyectivo coincide con el transporte en sentido contrario. |

## §§12.6–12.8 · Operaciones, unicidad y caracterización

| Entrada | Módulo y declaraciones | Correspondencia |
|---|---|---|
| Lema 12.6.1 | [Traces](../TratadoAnalisis/Chapter12/Traces.lean) · `trace_rational` | En todo cuerpo ordenado, la traza de la imagen de q es la sección racional δ(q). |
| Proposición 12.6.2 | [Transport](../TratadoAnalisis/Chapter12/Transport.lean) · `move_rational`, `transport_rational` <br> [Uniqueness](../TratadoAnalisis/Chapter12/Uniqueness.lean) · `transport_over` | Se conserva cada racional. Se demuestra la igualdad de composiciones con la copia canónica y con las incrustaciones dadas. |
| Lema 12.6.3 | [TraceArithmetic](../TratadoAnalisis/Chapter12/TraceArithmetic.lean) · `trace_sum` | q está en la traza de x + y si y solo si q < r + s para algún r en la traza de x y algún s en la de y. |
| Teorema 12.6.4 | [TraceArithmetic](../TratadoAnalisis/Chapter12/TraceArithmetic.lean) · `move_add` | La fórmula racional de la suma determina la misma traza en los dos cuerpos. |
| Corolario 12.6.5 | [TraceArithmetic](../TratadoAnalisis/Chapter12/TraceArithmetic.lean) · `move_zero`, `move_neg`, `move_sub` | El transporte preserva el cero, el opuesto y la resta. |
| Lema 12.6.6 | [TraceArithmetic](../TratadoAnalisis/Chapter12/TraceArithmetic.lean) · `trace_product` | Para x,y ≥ 0, la condición es q < 0 o bien q < rs con r,s estrictamente positivos en las trazas respectivas. Cubre los factores nulos. |
| Teorema 12.6.7 | [TraceArithmetic](../TratadoAnalisis/Chapter12/TraceArithmetic.lean) · `move_mul_nonneg`, `move_mul` | La fórmula de trazas da la multiplicatividad para factores no negativos. Los opuestos cubren todos los signos. |
| Teorema 12.6.8 | [TraceArithmetic](../TratadoAnalisis/Chapter12/TraceArithmetic.lean) · `move_one`, `move_recip`, `transport_embedding` <br> [Uniqueness](../TratadoAnalisis/Chapter12/Uniqueness.lean) · `transport_isomorphism` | La incrustación es biyectiva. También se prueba la preservación de la unidad y del recíproco para todo elemento no nulo. |
| Proposición 12.7.1 | [Uniqueness](../TratadoAnalisis/Chapter12/Uniqueness.lean) · `ordered_map_trace` | Todo triple funcional que preserva y refleja el orden estricto y conmuta con las copias racionales conserva las trazas. No requiere completitud. |
| Teorema 12.7.2 | [Uniqueness](../TratadoAnalisis/Chapter12/Uniqueness.lean) · `embedding_eq_transport`, `isomorphism_iff_transport`, `unique_isomorphism`, `unique_completion_isomorphism` | El transporte es el único isomorfismo compatible con las dos incrustaciones dadas. La prueba de igualdad vale incluso para una incrustación compatible. |
| Teorema 12.8.1 | [Characterization](../TratadoAnalisis/Chapter12/Characterization.lean) · `dedekind_completion`, `characterization` | La completación de Dedekind da la existencia. Para toda completación E hay un único isomorfismo sobre ℚ a ese modelo y coincide con el transporte. |
| Corolario 12.8.2 | [RationalUniqueness](../TratadoAnalisis/Chapter12/RationalUniqueness.lean) · `canonical_completion` <br> [Characterization](../TratadoAnalisis/Chapter12/Characterization.lean) · `complete_field_characterization` | Todo cuerpo ordenado completo con su copia canónica es una completación. Se obtiene la propiedad arquimediana y el único isomorfismo a Dedekind. |
| Corolario 12.8.3 | [Characterization](../TratadoAnalisis/Chapter12/Characterization.lean) · `cauchy_completion`, `phi_eq_transport` | La unicidad de §12.7.2 aplicada a `Comparison.canonical_isomorphism` de §11.9.4 identifica Φ con el transporte de Cauchy a Dedekind como igualdad de triples. |

## Decisiones de prueba

En §12.1, `natEncode` presenta todos los elementos de `omegaTA` por el lema `exists_natEncode_eq_of_mem`. La inducción en los códigos se conecta con el grafo numeral y la incrustación entera originales. En §12.2, los denominadores no nulos de cualquier signo entran en la evaluación. La comparación de clases usa representantes con denominador positivo.

En §§12.4–12.6 el transporte se define directamente por el supremo de la imagen de la traza. Para la suma, la primera interpolación da un racional r con j(q) − y < j(r) < x. La segunda da s con j(q) − j(r) < j(s) < y. Para el producto de dos factores no negativos, la desigualdad 0 ≤ j(q) < xy implica que y es positivo. Primero se divide por el factor y. Después se divide por la imagen del primer racional positivo obtenido. Así se consiguen los dos testigos sin elegir una familia de aproximaciones.

En §12.7, `IsoOver E F ι κ t` reúne el isomorfismo de cuerpos ordenados y la igualdad de triples `composeTriple rationalsTA E.S F.S t ι = κ`. La unicidad se obtiene comparando trazas en el destino. El teorema `unique_completion_isomorphism` admite directamente dos pruebas de `IsRationalOrderedCompletion`. Para §12.8.3 se aplica ese criterio de unicidad al isomorfismo concreto que ya conmuta con las dos incrustaciones.

## §12.9 · Alcance y verificación

La convención sobre ℝ se justifica por el único isomorfismo sobre ℚ. Se mantienen los portadores de Dedekind y de Cauchy cuando importa su representación. La igualdad demostrada en §12.8.3 es entre funciones. El supremo de una traza no proporciona por sí solo un algoritmo uniforme para convertir presentaciones.

La [auditoría de Lean](../tests/Chapter12Audit.lean) comprueba ejemplos de uso y los axiomas de todas las declaraciones de los once módulos, incluidas las privadas y las generadas. Solo admite `propext` y `Quot.sound`. Inspecciona las dependencias locales de tipos y pruebas. Para §12.7.2 exige la construcción por trazas y excluye el cuerpo de Cauchy, el portador de las cortaduras y los resultados de comparación salvo el predicado de isomorfismo. Para §12.8.3 exige tanto §11.9.4 como la unicidad.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter12Audit.lean
python3 scripts/check_release_v020.py
```

El [verificador acumulativo](../scripts/check_release_v020.py) mantiene por separado el inventario posterior al capítulo 8 y las huellas de la versión histórica v0.2.0.
