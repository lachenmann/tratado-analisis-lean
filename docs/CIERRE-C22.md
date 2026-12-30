# Capítulo 22 · Teorema fundamental del cálculo

El cotejo comprende las 27 entradas numeradas de la [revisión del manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos), desde `_tratado-cap22-01.md` hasta `_tratado-cap22-06.md`. El §22.0 es introductorio.

La [interfaz](../TratadoAnalisis/Chapter22/Calculus.lean) usa la integral de una función sobre un subintervalo contenido en su dominio. `HasIntegral.restrict` del capítulo 21 relaciona esta presentación con las restricciones tipadas. El acumulador requiere integrabilidad y los valores se obtienen por unicidad.

En §22.2 se prueba la derivada relativa en todo punto de acumulación donde haya continuidad, incluidos los extremos de un intervalo no degenerado. La prueba del escalón usa el cálculo del capítulo 21. En §22.3 el encierro se obtiene por inducción sobre las subdivisiones y aplicación del valor medio en cada celda no degenerada. En §§22.4–5 los valores de las derivadas interiores se especifican mediante funciones en el cerrado. Solo se pide continuidad de sus prolongaciones en los corolarios correspondientes. Los ejemplos mantienen el orden de los factores producido por la cadena y el signo del incremento.

| Entrada del tratado | Declaraciones de `TratadoAnalisis.Chapter22` |
|---|---|
| Definición 22.1.1 — Función integral acumulada | `accum`, `accum_spec` |
| Proposición 22.1.2 — Valores extremos e identidad exacta de los incrementos | `accum_endpoints`, `accum_increment` |
| Proposición 22.1.3 — Encierro del incremento y de su cociente medio | `accum_bounds`, `accum_mean` |
| Teorema 22.1.4 — Acotación global, condición de Lipschitz y continuidad uniforme | `accum_lipschitz`, `accum_uniform` |
| Lema 22.2.1 — Estimación del cociente incremental por la oscilación alrededor de un valor | `accum_oscillation` |
| Teorema 22.2.2 — Primera parte del teorema fundamental del cálculo: continuidad puntual | `accum_deriv` |
| Corolario 22.2.3 — Integranda continua sobre todo el intervalo | `accum_primitive`, `continuous_primitive` |
| Proposición 22.2.4 — Necesidad de una hipótesis local: el escalón y su acumulada | `accum_step`, `step_angle` |
| Definición 22.3.1 — Primitiva sobre un intervalo cerrado | `Primitive` |
| Lema 22.3.2 — El incremento de una primitiva queda encerrado entre las sumas de Darboux | `primitive_bracket` |
| Teorema 22.3.3 — Regla de Newton–Leibniz para integrandas integrables que admiten primitiva | `newton_leibniz` |
| Proposición 22.3.4 — Dos primitivas difieren en una constante | `Primitive.difference` |
| Corolario 22.3.5 — Existencia de primitivas para integrandas continuas y fórmula clásica | `continuous_primitive`, `newton_leibniz` |
| Corolario 22.3.6 — Newton–Leibniz en cualquier subintervalo ordenado | `Primitive.increment` |
| Teorema 22.4.1 — Integración por partes bajo hipótesis exactas de integrabilidad | `product_primitive`, `by_parts` |
| Corolario 22.4.2 — Versión para derivadas con prolongaciones continuas | `by_parts_cont` |
| Corolario 22.4.3 — Integración por partes en subintervalos ordenados | `by_parts` |
| Proposición 22.4.4 — Primer cálculo por integración por partes: la función identidad | `integral_identity` |
| Lema 22.5.1 — Regla de la cadena para la acumulada, incluidos los extremos de su dominio | `accum_chain` |
| Teorema 22.5.2 — Cambio de variable con integrabilidad explícita y extremos ordenados | `substitution_ordered`, `substitution_reverse` |
| Corolario 22.5.3 — Versión de uso corriente con derivada prolongable continuamente | `substitution_cont` |
| Corolario 22.5.4 — La sustitución en cada subintervalo ordenado | `substitution` |
| Proposición 22.5.5 — Dos ejemplos: retorno no monótono e inversión de extremos | `round_trip`, `reversed_example` |
| Proposición 22.6.1 — Reconstrucción de la acumulada desde cualquier primitiva | `accum_reconstruction` |
| Teorema 22.6.2 — Linealidad de la acumulación para funciones integrables | `accum_linear` |
| Proposición 22.6.3 — Cambio del origen de acumulación | `accum_base` |
| Corolario 22.6.4 — Determinación de una integranda continua por su acumulada | `accum_injective` |

La [auditoría](../tests/Chapter22Audit.lean) comprueba dependencias y axiomas de los módulos del capítulo.
