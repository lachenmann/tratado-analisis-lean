# Capítulo 17 · Continuidad

Este cotejo relaciona las 36 entradas de §§17.1–17.6 de la [edición publicada](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-17-continuidad.html) con su formalización. La [revisión del manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos) contiene la introducción de §17.0 y las seis secciones en los archivos `_tratado-cap17-00.md` a `_tratado-cap17-06.md`. Hay 4 definiciones, 11 proposiciones, 11 teoremas, 7 corolarios y 3 lemas.

La [interfaz pública](../TratadoAnalisis/Chapter17/Continuity.lean) reúne 16 módulos. En este ejemplo el cuadrado admite un mismo radio para todos los pares de puntos de cualquier subconjunto acotado de la recta.

```lean
import TratadoAnalisis.Chapter17.Continuity

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter16 TratadoAnalisis.Chapter17

example {F : OrderedFieldData} {D : Set (El F)} (h : BoundedDomain D) :
    Uniform (restrictFun (squareFun F) (Set.subset_univ D)) :=
  uniform_square_restrict h
```

## Qué se exige en el centro

Se trabaja en el cuerpo ordenado del [capítulo 12](CIERRE-C12.md) con las bolas del [capítulo 15](CIERRE-C15.md). Para una función `f : RFun D` del [capítulo 16](CIERRE-C16.md), el tipo `Point D` lleva la prueba de pertenencia. Un radio `r : Rad F` lleva la prueba de positividad.

| Afirmación | Centro y dominio | Elección del radio |
|---|---|---|
| `HasLimit f a L` | El dominio acumula en `a`. Se excluye el centro. | Para cada tolerancia se controlan las imágenes próximas a `L`. |
| `ContAt f p` | `p : Point D`. La bola relativa incluye a `p`. | El radio puede depender de `p` y de la tolerancia. La referencia es `f p`. |
| `Cont f` | Se exige continuidad en cada punto de `D`. | Cada punto admite sus propios radios. |
| `Uniform f` | Se consideran todos los pares de puntos de `D`. | Para cada tolerancia se da un radio común a todos los pares. |

Una función arbitraria sobre dos puntos es continua. En un punto de acumulación del dominio, la continuidad equivale a tener como límite el valor de la función. El ejemplo `discontinuous_spike` tiene límite cero y valor uno en el origen. El argumento `spike_witness` da un infractor por cada radio.

## Alcance lógico y dominios

- La implicación directa del criterio secuencial admite sucesiones que visitan el centro. El parámetro `em` expresa tercero excluido. Con la completitud `C` se obtiene la equivalencia entre la discontinuidad y la existencia de una familia de conjuntos de infractores no vacíos a la escala del capítulo 15.
- Con una enumeración dada del dominio, el primer índice infractor de cada escala define un triple de ω en ω. Componerlo con la enumeración produce una sucesión. El criterio acepta una sobreyección dada como triple de ω en el dominio. Los valores se recuperan por unicidad. La copia racional dispone de esa enumeración. Solo `continuity_with_choice` recibe como argumento la elección numerable de reales de §15.8.9.
- Para recuperar un abierto ambiente se toma la unión de todas las bolas admisibles. Esta construcción evita elegir un radio por cada punto. La preimagen `effective f V` está definida incluso cuando la función carece de inversa.
- El recíproco y el cociente se evalúan sobre `nonzeroDomain g`. La composición se evalúa sobre la preimagen del dominio exterior. Estos dominios pueden ser vacíos. En el cociente uniforme, `Separated g` exige una cota inferior positiva del módulo del denominador únicamente donde este es distinto de cero.

## Polinomios y raíces

Los coeficientes `c : Coeffs F m` se dan para cada índice natural entre cero y `m`, incluidos los extremos. Se conserva la correspondencia en ambos sentidos con un triple sobre el dominio finito codificado en ω. La evaluación es la suma parcial de índice `m` del [capítulo 14](CIERRE-C14.md). Se admiten los coeficientes finales nulos y la cota de grado cero. El ejemplo de cancelación muestra que el cociente de `x²−1` por `x−1` y la función `x+1` tienen triples distintos aunque coincidan donde está definido el cociente.

El índice Lean `n` de `rootFun em C n` representa el índice positivo `n+1` de §14.9. En particular, `rootFun em C 1` es la raíz cuadrada. El radio explícito `ε^(n+1)` da la continuidad uniforme y luego la continuidad en cada punto, incluido cero. El dominio de la raíz de `1−x²` es exactamente el intervalo cerrado de −1 a 1.

## Correspondencia por entrada

Las declaraciones de las tablas pertenecen a `TratadoAnalisis.Chapter17`.

## §17.1 · Definición puntual y relación exacta con el límite

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 17.1.1 | [Core](../TratadoAnalisis/Chapter17/Core.lean) · `ContAt`, `Cont`<br>[Pointwise](../TratadoAnalisis/Chapter17/Pointwise.lean) · `continuous_at_iff` | Continuidad con pertenencia al dominio y fórmula equivalente con tolerancias y radios reales positivos. |
| Proposición 17.1.2 | [Images](../TratadoAnalisis/Chapter17/Images.lean) · `localImage`, `local_image_iff`, `image_contains_center`, `continuous_image_iff`, `triple_continuous_iff` | La imagen de la bola relativa contiene la imagen del centro. Se prueba la inclusión para un triple dado. |
| Proposición 17.1.3 | [Pointwise](../TratadoAnalisis/Chapter17/Pointwise.lean) · `continuous_isolated`, `continuous_of_not_acc`, `continuous_pair` | El aislamiento fuerza que todos los argumentos de una bola relativa coincidan con el centro. |
| Teorema 17.1.4 | [Core](../TratadoAnalisis/Chapter17/Core.lean) · `ContAt.limit`<br>[Pointwise](../TratadoAnalisis/Chapter17/Pointwise.lean) · `continuous_iff_limit`, `discontinuous_spike`, `spike_witness` | Con acumulación, el límite debe existir y coincidir con el valor puntual. El ejemplo en el origen separa las dos exigencias. |
| Corolario 17.1.5 | [Pointwise](../TratadoAnalisis/Chapter17/Pointwise.lean) · `continuous_cases`<br>[Continuity](../TratadoAnalisis/Chapter17/Continuity.lean) · `cont_iff_limits` | Disyunción entre aislamiento y límite correcto. La formulación global comprueba los límites solo en los puntos del dominio que acumulan. |

## §17.2 · Criterio secuencial y alcance fundacional

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Proposición 17.2.1 | [Sequential](../TratadoAnalisis/Chapter17/Sequential.lean) · `SeqContAt`, `seqCont_points`, `ContAt.sequential`, `seq_range_iff`, `seqCont_graph`, `isolated_eventually_constant`<br>[TypedSequences](../TratadoAnalisis/Chapter17/TypedSequences.lean) · `sequence_from_triple`, `seqCont_typed` | Paso a imágenes por composición de triples. Una sucesión que converge a un punto aislado del dominio termina siendo constante. |
| Lema 17.2.2 | [Sequential](../TratadoAnalisis/Chapter17/Sequential.lean) · `contViolators`, `center_not_violator`, `contViolators_eq`, `contViolators_family`, `cont_violations`, `cont_failure_iff` | Una tolerancia fija y la escala de radios determinan la familia de infractores. La desigualdad de salida excluye automáticamente al centro. |
| Teorema 17.2.3 | [Sequential](../TratadoAnalisis/Chapter17/Sequential.lean) · `enumerates_triple`, `first_violator_graph`, `cont_counterexample`, `enumerated_continuity`<br>[TypedSequences](../TratadoAnalisis/Chapter17/TypedSequences.lean) · `enumeration_from_triple`, `continuity_from_surjection` | La enumeración y el grafo de índices mínimos dan una sucesión con imágenes que refutan la continuidad secuencial. |
| Teorema 17.2.4 | [Sequential](../TratadoAnalisis/Chapter17/Sequential.lean) · `continuity_with_choice` | Para un dominio arbitrario se aplica la hipótesis explícita de elección numerable a la familia de infractores. |
| Corolario 17.2.5 | [Sequential](../TratadoAnalisis/Chapter17/Sequential.lean) · `rational_enumeration_triple`, `rational_continuity` | La enumeración de la imagen racional suministra el criterio sin elección numerable. |

## §17.3 · Continuidad y preimágenes de conjuntos abiertos

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 17.3.1 | [Relative](../TratadoAnalisis/Chapter17/Relative.lean) · `RelativeOpen`, `RelativeClosed`, `RelativeOpen.sub`, `relative_self`, `relative_empty` | El ambiente y la inclusión en el dominio se conservan en ambas definiciones. |
| Proposición 17.3.2 | [Relative](../TratadoAnalisis/Chapter17/Relative.lean) · `GoodBall`, `relativeAmbient`, `relativeAmbient_union`, `relativeAmbient_open`, `relative_balls`, `relative_closed_iff` | Criterio relativo por bolas, unión de todas las bolas admisibles y representación por un cerrado de la recta. |
| Proposición 17.3.3 | [Relative](../TratadoAnalisis/Chapter17/Relative.lean) · `contAt_open_iff` | La preimagen de cada abierto que contiene el valor incluye un abierto relativo que contiene el punto. |
| Teorema 17.3.4 | [Relative](../TratadoAnalisis/Chapter17/Relative.lean) · `cont_open_iff`, `cont_open_graph`, `empty_continuity`, `relative_inclusion_example` | Preimágenes de abiertos y formulación sobre triples. En el intervalo cerrado unidad, la preimagen del ejemplo es relativamente abierta y no es abierta en la recta. |
| Corolario 17.3.5 | [Relative](../TratadoAnalisis/Chapter17/Relative.lean) · `preimage_complement`, `cont_closed_iff` | La preimagen de un complemento es el complemento relativo de la preimagen. |

## §17.4 · Álgebra y composición de funciones continuas

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Proposición 17.4.1 | [Algebra](../TratadoAnalisis/Chapter17/Algebra.lean) · `constFun`, `inclusion`, `basic_graphs`, `continuous_const`, `continuous_inclusion` | Los triples de las constantes y la inclusión tienen codominio real y son continuos sobre todo dominio. |
| Lema 17.4.2 | [Algebra](../TratadoAnalisis/Chapter17/Algebra.lean) · `ContAt.bounded`, `ContAt.absolute`, `ContAt.separated`, `ContAt.nonzero_domain` | Cota local por el módulo del valor central más uno. Un valor no nulo da separación por la mitad de su módulo. |
| Teorema 17.4.3 | [Algebra](../TratadoAnalisis/Chapter17/Algebra.lean) · `ContAt.add`, `ContAt.neg`, `ContAt.sub`, `ContAt.scale`, `ContAt.mul`, `ContAt.absolute`, `add_close`, `mul_close` | Estimaciones puntuales mediante radios comunes y la desigualdad triangular inversa. |
| Teorema 17.4.4 | [Algebra](../TratadoAnalisis/Chapter17/Algebra.lean) · `reciprocal_close`, `ContAt.reciprocal`, `ContAt.quotient`, `quotient_inclusion` | Se prueba la continuidad en el dominio de denominador no nulo, incluido el ejemplo del recíproco en la recta perforada. |
| Teorema 17.4.5 | [Algebra](../TratadoAnalisis/Chapter17/Algebra.lean) · `ContAt.compose`, `ContAt.compose_all` | La continuidad exterior controla también los argumentos que alcanzan el valor intermedio. |
| Corolario 17.4.6 | [Core](../TratadoAnalisis/Chapter17/Core.lean) · `ContAt.restrict`, `Cont.restrict`<br>[Algebra](../TratadoAnalisis/Chapter17/Algebra.lean) · `Cont.add`, `Cont.sub`, `Cont.scale`, `Cont.mul`, `Cont.absolute`, `Cont.reciprocal`, `Cont.quotient`, `Cont.compose`, `Cont.compose_all` | Las operaciones conservan la continuidad global en sus respectivos dominios. |

## §17.5 · Continuidad de las funciones elementales disponibles

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 17.5.1 | [Polynomials](../TratadoAnalisis/Chapter17/Polynomials.lean) · `Coeffs`, `polyTerms`, `poly_term`, `poly_tail`, `polyPrefix`, `polynomial`, `polynomial_constant`<br>[Coefficients](../TratadoAnalisis/Chapter17/Coefficients.lean) · `coeffDomain`, `mem_coeff`, `coeffGraph`, `coeff_function`, `coeff_value`, `readCoeffs`, `coeff_read`, `read_coeff_graph`, `terms_graph`, `polynomial_graph`, `polynomial_from_triple` | Se codifican el dominio finito y los coeficientes. La sucesión vale cero después del último índice y la suma inicial determina un triple único. |
| Proposición 17.5.2 | [Polynomials](../TratadoAnalisis/Chapter17/Polynomials.lean) · `powerFun`, `continuous_power` | Inducción por producto con la inclusión, empezando por la constante uno incluso en el origen. |
| Teorema 17.5.3 | [Polynomials](../TratadoAnalisis/Chapter17/Polynomials.lean) · `poly_zero`, `poly_step`, `continuous_prefix`, `continuous_polynomial`<br>[Examples](../TratadoAnalisis/Chapter17/Examples.lean) · `quadraticCoeffs`, `quadratic_value`, `square_minus_two` | Continuidad de cada suma inicial por inducción y del polinomio cuadrático del ejemplo. |
| Corolario 17.5.4 | [Polynomials](../TratadoAnalisis/Chapter17/Polynomials.lean) · `rationalFun`, `continuous_rational`, `zero_denominator`<br>[Examples](../TratadoAnalisis/Chapter17/Examples.lean) · `linearCoeffs`, `linear_value`, `puncturedQuotient`, `punctured_domain`, `punctured_value`, `continuous_punctured`, `cancellation_distinct` | La longitud de las dos listas puede diferir. Se verifican el denominador idénticamente nulo y el ejemplo del factor cancelado. |
| Lema 17.5.5 | [Roots](../TratadoAnalisis/Chapter17/Roots.lean) · `power_separation` | Para argumentos no negativos, la potencia de la distancia no supera la distancia de las potencias. |
| Teorema 17.5.6 | [Roots](../TratadoAnalisis/Chapter17/Roots.lean) · `nonnegativeRay`, `nonnegative_encode`, `rootFun`, `rootFun_value`, `rootFun_spec`, `continuous_root` | Se identifica la semirrecta y se verifica el valor del grafo de raíz de §14.9. La continuidad abarca el extremo cero. |
| Corolario 17.5.7 | [Roots](../TratadoAnalisis/Chapter17/Roots.lean) · `continuous_radical`, `circleRadicand`, `semicircle_domain`, `continuous_semicircle` | El dominio efectivo es la preimagen de los reales no negativos. Se demuestra la continuidad del semicírculo superior en su dominio exacto. |

## §17.6 · Continuidad uniforme: un radio común para todo el dominio

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 17.6.1 | [Core](../TratadoAnalisis/Chapter17/Core.lean) · `Uniform`<br>[Pointwise](../TratadoAnalisis/Chapter17/Pointwise.lean) · `uniform_iff`, `uniform_empty` | El radio precede a ambos argumentos y la definición cubre el dominio vacío. |
| Proposición 17.6.2 | [Core](../TratadoAnalisis/Chapter17/Core.lean) · `Uniform.cont`, `Uniform.restrict`<br>[Continuity](../TratadoAnalisis/Chapter17/Continuity.lean) · `uniform_criteria` | La uniformidad implica continuidad puntual y se conserva al restringir el dominio. |
| Proposición 17.6.3 | [UniformAlgebra](../TratadoAnalisis/Chapter17/UniformAlgebra.lean) · `enlarged`, `uniform_of_lipschitz`, `uniform_const`, `uniform_inclusion` | Se divide la tolerancia por la constante de Lipschitz más uno, también para la constante cero. |
| Teorema 17.6.4 | [Core](../TratadoAnalisis/Chapter17/Core.lean) · `BoundedFun`, `Separated`<br>[UniformAlgebra](../TratadoAnalisis/Chapter17/UniformAlgebra.lean) · `Uniform.add`, `Uniform.sub`, `Uniform.scale`, `Uniform.absolute`, `Uniform.mul`, `Uniform.reciprocal`, `Separated.bounded_reciprocal`, `Uniform.quotient` | Para el producto se usan cotas de ambos factores. Para el cociente se acota el numerador y se separa el denominador de cero sobre el dominio efectivo. |
| Teorema 17.6.5 | [UniformAlgebra](../TratadoAnalisis/Chapter17/UniformAlgebra.lean) · `Uniform.compose`, `Uniform.compose_all` | Se encadenan los radios de las dos funciones sobre el dominio efectivo o sobre el dominio original si toda la imagen es admisible. |
| Proposición 17.6.6 | [Roots](../TratadoAnalisis/Chapter17/Roots.lean) · `rootRadius`, `root_modulus`, `uniform_root` | La potencia positiva de la tolerancia da un radio uniforme en toda la semirrecta. |
| Proposición 17.6.7 | [Counterexamples](../TratadoAnalisis/Chapter17/Counterexamples.lean) · `squareFun`, `unitDomain`, `unitRecip`, `square_witness`, `square_not_uniform`, `unitRecip_witness`, `unitRecip_not_uniform`<br>[UniformExamples](../TratadoAnalisis/Chapter17/UniformExamples.lean) · `continuous_square`, `square_lipschitz`, `uniform_square_restrict`, `continuous_unitRecip`, `unit_not_separated`, `nonuniform_examples` | Pares explícitos refutan la uniformidad del cuadrado en la recta y del recíproco en el intervalo abierto en cero y cerrado en uno. Con cota de módulo M, el cuadrado admite constante de Lipschitz 2M. |
| Corolario 17.6.8 | [Bounds](../TratadoAnalisis/Chapter17/Bounds.lean) · `BoundedDomain`, `bounded_inclusion_iff`, `power_bound`, `polynomial_bound`, `bounded_uniform_power`, `bounded_uniform_prefix`, `bounded_uniform_polynomial`, `uniform_rational`, `rational_domain`<br>[Continuity](../TratadoAnalisis/Chapter17/Continuity.lean) · `restrict_rational`, `rational_on_bounded` | Cota por suma finita y uniformidad sobre conjuntos acotados. El cociente restringido coincide con el cociente de las restricciones y requiere separación en su dominio. |

## Verificación

La [auditoría](../tests/Chapter17Audit.lean) comprueba 56 ejemplos, incluida la continuidad uniforme de la raíz cuadrada en las completaciones de Dedekind y Cauchy. Recorre las dependencias de los tipos y las pruebas. Verifica que la hipótesis `CountableChoice` queda circunscrita a §17.2.4 y comprueba el uso de los grafos, la elección de índices mínimos y las cotas de las operaciones uniformes.

Los 16 módulos contienen **206 declaraciones públicas** (168 teoremas, 37 definiciones y una abreviatura). El barrido de axiomas incluye 227 declaraciones al incorporar las privadas y las generadas. Solo se admiten `propext` y `Quot.sound`. El [verificador acumulativo](../scripts/check_release_v020.py) incluye el inventario de este capítulo y mantiene la comprobación separada de las 1.230 huellas históricas de v0.2.0.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter17Audit.lean
python3 scripts/check_release_v020.py
```
