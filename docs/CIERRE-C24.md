# Capítulo 24 · Series de potencias

La [interfaz](../TratadoAnalisis/Chapter24/PowerSeries.lean) reúne las 47 entradas de §§24.1–9 del [manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos), archivos `_tratado-cap24-01.md` a `_tratado-cap24-09.md`. El §24.0 introduce el problema. La [auditoría](../tests/Chapter24Audit.lean) recorre las dependencias de las declaraciones del capítulo.

## §§24.1–2 · Centro, dominio y radio

La sucesión de coeficientes se evalúa sobre el portador del cuerpo. La aplicación suma solo acepta puntos del conjunto de convergencia. Los triples de las familias de términos y de las sumas parciales se obtienen aplicando `Chapter23.family_mem` y `Chapter23.family_term` a `terms` y a `Chapter23.partialSums`. En `InteriorRadius` el testigo es un desplazamiento con signo y se compara su magnitud con la distancia indicada. La formulación del radio finito se identifica con el supremo de las distancias admitidas para cualquier centro. La alternativa de radio infinito se expresa por la ausencia de cota real.

| Entrada | Declaraciones |
|---|---|
| 24.1.1 | `term`, `terms` |
| 24.1.2 | `series_graph`, `Chapter23.family_term`, `Chapter23.partialSums` |
| 24.1.3 | `convergence` |
| 24.1.4 | `center_sum`, `center_converges` |
| 24.1.5 | `powerSum`, `powerSum_spec`, `powerSum_unique` |
| 24.1.6 | `evaluated_bound`, por `Chapter14.terms_zero` y `Chapter13.Tends.bounded` |
| 24.1.7 | `radius_majorant`, `interior_absolute` |
| 24.2.1 | `distances`, `InteriorRadius` |
| 24.2.2 | `smaller_distance`, con el caso de igualdad por sustitución |
| 24.2.3 | `FiniteRadius`, `InfiniteRadius`, `finite_radius_iff` |
| 24.2.4 | `radius_classification`, `FiniteRadius.exclusive`, `radius_domain`, `interior_absolute` |

## §§24.2–4 · Ejemplos, extremos y coeficientes

La construcción de los cuatro ejemplos de §24.3.3 fija el radio por comparación en el interior y por la condición necesaria en el exterior. Para §24.3.2 se usa el límite de los cocientes de la sucesión telescópica de §14 y se multiplica su cota inferior por la potencia geométrica. La serie adicional con dos extremos condicionales intercala ceros en la armónica alternada y controla por separado las sumas parciales pares e impares. Las formas de §24.3.4 se expresan mediante la unión del intervalo abierto con los extremos admitidos. En §24.4 la fórmula de Cauchy–Hadamard distingue la falta de cota superior de los dos casos con límite superior finito. La invariancia por cambios finitos se demuestra directamente con bloques de Cauchy.

| Entrada | Declaraciones |
|---|---|
| 24.2.5, radio positivo | [Boundary](../TratadoAnalisis/Chapter24/Boundary.lean) · `boundary_pair`, `endpointSet`, `convergence_split` |
| 24.2.6 | [RadiusExamples](../TratadoAnalisis/Chapter24/RadiusExamples.lean) · `zero_radius_example`, `infinite_radius_example`, `scaled_geometric`, `prescribed_example` |
| 24.3.1 | [Boundary](../TratadoAnalisis/Chapter24/Boundary.lean) · `right_term`, `left_term`, `mag_alternate`, `endpoint_absolute`, `endpoint_conditional` |
| 24.3.2 | [Boundary](../TratadoAnalisis/Chapter24/Boundary.lean) · `quadratic_lower`, `quadratic_not_null` |
| 24.3.3 | [Boundary](../TratadoAnalisis/Chapter24/Boundary.lean) · `radial_radius`, `neither_endpoint`, `left_endpoint_only`, `right_endpoint_only`, `both_endpoints`, `evenOnly_sums`, `both_conditional` |
| 24.3.4 | [Boundary](../TratadoAnalisis/Chapter24/Boundary.lean) · `endpoint_cases`, `convergence_shapes` |
| 24.4.1 | [Hadamard](../TratadoAnalisis/Chapter24/Hadamard.lean) · `root_evaluation`, `term_root`, `evaluated_magnitude` |
| 24.4.2 | [Hadamard](../TratadoAnalisis/Chapter24/Hadamard.lean) · `tail_above` |
| 24.4.3 | [Hadamard](../TratadoAnalisis/Chapter24/Hadamard.lean) · `hadamard_inside`, `hadamard_outside`, `roots_unbounded_radius`, `hadamard_zero`, `hadamard_positive`, `cauchy_hadamard`<br>[RadiusExamples](../TratadoAnalisis/Chapter24/RadiusExamples.lean) · `oscillating_not_convergent`, `oscillating_sup`, `oscillating_radius` |
| 24.4.4 | [Hadamard](../TratadoAnalisis/Chapter24/Hadamard.lean) · `same_distances`, `unchanged_tail`, `same_radii` |

## §§24.5–8 · Operaciones en el interior

En §§24.5–8 la hipótesis local `InteriorRadius` permite trabajar en cualquier conjunto a distancia uniformemente interior o, al derivar, en cualquier abierto de puntos interiores. El ejemplo geométrico de §24.5.4 usa la continuidad de la potencia de índice fijo en 1 para producir un término de magnitud superior a la mitad. En §24.6 se deriva la serie de primitivas por el teorema de §23.5 y después se aplican Newton–Leibniz y la unicidad de la integral con los extremos ordenados. El valor en el centro se deduce de `primitive_center` por unicidad del límite. La transformación formal conserva el radio finito, incluso nulo, y el infinito. Las derivadas de todos los órdenes forman una única cadena sobre el dominio abierto dado. El resultado sobre los polinomios de Taylor vale en todo el cuerpo.

| Entrada | Declaraciones |
|---|---|
| 24.5.1 | [Uniform](../TratadoAnalisis/Chapter24/Uniform.lean) · `radial_bound`, `power_bound_on`, `scaled_geo_sums`, `geo_error`, `radial_segment`, `radial_error`, `radial_uniform` |
| 24.5.2 | [Uniform](../TratadoAnalisis/Chapter24/Uniform.lean) · `radial_convergence`, `radial_uniform`, `radial_sum`, `radial_error` |
| 24.5.3 | [Uniform](../TratadoAnalisis/Chapter24/Uniform.lean) · `centered_cont`, `interior_cont` |
| 24.5.4 | [UniformExample](../TratadoAnalisis/Chapter24/UniformExample.lean) · `geometric_not_uniform` |
| 24.6.1 | [Integral](../TratadoAnalisis/Chapter24/Integral.lean) · `primitiveTerm`, `primitiveTerms`, `integrated`, `primitive_cont`, `primitive_deriv`, `monomial_integral` |
| 24.6.2 | [Integral](../TratadoAnalisis/Chapter24/Integral.lean) · `interval_radius`, `radius_pair`, `power_integral`, `integral_tail` |
| 24.6.3 | [Primitive](../TratadoAnalisis/Chapter24/Primitive.lean) · `primitive_bound`, `primitive_center`, `primitive_uniform`, `primitive_exists`, `primitive_tail`, `normalized_integrals` |
| 24.6.4 | [Primitive](../TratadoAnalisis/Chapter24/Primitive.lean) · `primitive_partial_deriv`, `primitive_derivative`, `primitive_ordered`, `normalized_unique` |
| 24.7.1 | [Derivative](../TratadoAnalisis/Chapter24/Derivative.lean) · `formalDeriv`<br>[Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `formal_operator` |
| 24.7.2 | [Derivative](../TratadoAnalisis/Chapter24/Derivative.lean) · `linear_sum_bound`, `linear_absorption` |
| 24.7.3 | [Derivative](../TratadoAnalisis/Chapter24/Derivative.lean) · `derivative_bound`, `summable_of_geometric`, `derivative_converges`, `original_converges`, `derivative_interior`, `same_finite_radius`, `same_infinite_radius` |
| 24.7.4 | [Derivative](../TratadoAnalisis/Chapter24/Derivative.lean) · `derivative_error`, `derivative_interior`<br>[Uniform](../TratadoAnalisis/Chapter24/Uniform.lean) · `radial_uniform`, `radial_sum`<br>[Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `iterated_uniform` |
| 24.7.5 | [Monomials](../TratadoAnalisis/Chapter24/Monomials.lean) · `derivative_partial`, `next_uniform`, `restrict_deriv_back`, `local_segment`, `closed_power_deriv`, `power_deriv` |
| 24.8.1 | [Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `iterateCoeffs`, `iterates_unique`, `formal_operator` |
| 24.8.2 | [Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `factorial_coefficient`, `iterated_formula`, `iterated_center` |
| 24.8.3 | [Smooth](../TratadoAnalisis/Chapter24/Smooth.lean) · `SmoothChain`, `SmoothChain.restrict`<br>[Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `iterated_radius`, `iterated_uniform`, `power_chain` |
| 24.8.4 | [Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `recover_coefficients` |
| 24.8.5 | [Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `smooth_unique`, `coefficients_unique` |
| 24.8.6 | [Iterates](../TratadoAnalisis/Chapter24/Iterates.lean) · `taylor_partial` |

## §24.9 · Series de Taylor, resto y analiticidad real

La familia de derivadas `SmoothChain` de §24.8 fija las funciones en un dominio común. En cada centro la analiticidad pide una representación sobre alguna bola contenida en el dominio y en el interior radial. El radio y los coeficientes pueden depender del centro.

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 24.9.1 | [Analytic](../TratadoAnalisis/Chapter24/Analytic.lean) · `InfinitelyDifferentiable`, `taylorSeq`, `truncations`, `errors`, `truncations_eq`, `errors_center` | Los coeficientes usan el recíproco del factorial real de §20.8. El resto se anula en el centro para todo orden. |
| Proposición 24.9.2 | [Analytic](../TratadoAnalisis/Chapter24/Analytic.lean) · `errors_mag`, `errors_iff`, `errors_sum`, `uniform_errors_iff` | Los mismos índices controlan los restos y las sumas parciales. La suma sólo se evalúa donde la serie converge. |
| Definición 24.9.3 | [Analytic](../TratadoAnalisis/Chapter24/Analytic.lean) · `Represents`, `AnalyticAt`, `Analytic` | La representación local usa el predicado de convergencia al valor de la función. |
| Teorema 24.9.4 | [Analytic](../TratadoAnalisis/Chapter24/Analytic.lean) · `represented_coeffs`, `analytic_iff`, `uniform_taylor` | Unicidad de los coeficientes por restricción de la cadena al abierto. El resto converge uniformemente en subconjuntos cuya distancia al centro tiene una cota interior al radio. |
| Corolario 24.9.5 | [Growth](../TratadoAnalisis/Chapter24/Growth.lean) · `GrowthBound`, `smooth_finite`, `growth_radius`, `growth_estimate`, `geometric_errors`, `growth_uniform`, `analytic_of_growth` | Taylor finito sobre el intervalo cerrado da una cota geométrica de razón 1/2 en un intervalo menor. |
| Lema 24.9.6 | [Entire](../TratadoAnalisis/Chapter24/Entire.lean) · `invFac_positive_series`, `invFac_entire`, `invFac_fixed`, `auxExp_deriv`, `auxExp_bound`, `auxExp_one` | La recurrencia del factorial permite comparar las colas con una geométrica. La serie entera auxiliar coincide con su derivada y domina cada término en argumentos no negativos. |
| Teorema 24.9.7 | [FlatBase](../TratadoAnalisis/Chapter24/FlatBase.lean) · `flat`, `flat_pos`, `flat_deriv_pos`<br>[FlatLimit](../TratadoAnalisis/Chapter24/FlatLimit.lean) · `flat_decay`, `flat_term_origin`<br>[Flat](../TratadoAnalisis/Chapter24/Flat.lean) · `flat_chain`, `flat_smooth`, `flat_vanishes`, `flat_taylor`, `flat_not_analytic` | La función es positiva a la derecha, todas sus derivadas en cero se anulan y su serie de radio infinito suma cero en toda la recta. |

En §24.9.7 se usa la misma función del manuscrito, nula para x ≤ 0 y recíproca de la serie auxiliar evaluada en 1/x² para x > 0. Para organizar las derivadas se trabaja directamente con los términos Yₙ(x) = φ(x)(1/x)ⁿ, prolongados por cero en la semirrecta no positiva. La cota factorial demuestra la derivabilidad en el origen de cada Yₙ. La regla Yₙ′ = 2Yₙ₊₃ − nYₙ₊₁ permite iterar por recursión mediante `flatOp` y `flatIter`. Es la recurrencia polinómica del texto aplicada a cada monomio.
