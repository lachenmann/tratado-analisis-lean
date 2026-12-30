# Capítulo 19 · Derivación

El cotejo comprende las 39 entradas numeradas de la [revisión del manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos), desde `_tratado-cap19-01.md` hasta `_tratado-cap19-08.md`. El §19.0 es introductorio.

La [interfaz](../TratadoAnalisis/Chapter19/Differentiation.lean) mantiene el centro como punto del dominio. El cociente incremental usa el dominio perforado y la derivabilidad exige acumulación. El operador de derivación recibe la prueba de existencia. La factorización continua permite incrementos interiores nulos al componer. La prueba para el valor absoluto usa también la continuidad de la inclusión y `Cont.absolute` del capítulo 17.

En §19.7.5(i) se usan dos semirrectas en lugar de una sucesión discreta. Una rama coincide con la identidad cerca de cero y la otra se traslada una unidad. Las imágenes se aproximan a cero por lados distintos, aunque las preimágenes de la segunda rama se mantienen fuera de la bola unidad. Para (ii) se restringe el cuadrado a [0,1]. En §19.8 los criterios cuantificados usan puntos ya perforados, y `side_cont` se aplica a la restricción de cada lado activo junto con el centro.

| Entrada del tratado | Declaraciones de `TratadoAnalisis.Chapter19` |
|---|---|
| Definición 19.1.1 — Cociente incremental en un punto | `puncture`, `slope`, `slope_spec`, `slope_graph` |
| Lema 19.1.2 — Perforar el dominio preserva la acumulación en el centro | `puncture_acc` |
| Definición 19.1.3 — Derivabilidad en un punto | `Deriv`, `DifferentiableAt` |
| Proposición 19.1.4 — Unicidad y criterio cuantificado de la derivada | `Deriv.unique`, `deriv_iff` |
| Notación 19.1.5 — Valor de la derivada | `derivative`, `derivative_spec` |
| Proposición 19.1.6 — Primeros cálculos: funciones afines y función cuadrática | `deriv_affine`, `deriv_square` |
| Teorema 19.2.1 — Toda función derivable en un punto es continua en él | `Deriv.cont` |
| Corolario 19.2.2 — Control lineal local respecto del centro | `Deriv.local_bound` |
| Proposición 19.2.3 — La continuidad no implica derivabilidad | `mag_sides` |
| Definición 19.3.1 — Aproximación afín local y error de primer orden | `linearization`, `residual`, `FirstOrder` |
| Proposición 19.3.2 — Unicidad del coeficiente de primer orden | `FirstOrder.unique` |
| Teorema 19.3.3 — Caracterización de la derivabilidad por aproximación lineal | `first_order_iff`, `derivative_characterization` |
| Proposición 19.3.4 — Exactitud afín y error cuadrático | `affine_exact`, `square_residual` |
| Teorema 19.4.1 — Regla de derivación de la suma | `Deriv.add` |
| Corolario 19.4.2 — Multiplicación por escalares, opuestos y diferencias | `Deriv.scale`, `Deriv.neg`, `Deriv.sub` |
| Teorema 19.4.3 — Regla de derivación del producto | `Deriv.mul` |
| Corolario 19.4.4 — Derivada del cuadrado de una función | `Deriv.square` |
| Lema 19.5.1 — La coincidencia local conserva la acumulación | `local_acc` |
| Proposición 19.5.2 — Restricción de una función derivable | `Deriv.restrict` |
| Teorema 19.5.3 — Regla de derivación del recíproco | `Deriv.reciprocal` |
| Teorema 19.5.4 — Regla de derivación del cociente | `Deriv.quotient` |
| Corolario 19.5.5 — Funciones fraccionarias afines y ceros excluidos | `fractional_affine` |
| Lema 19.6.1 — Extensión continua del cociente incremental exterior | `extension`, `Deriv.factor`, `Factor.deriv` |
| Teorema 19.6.2 — Regla de la cadena en el dominio efectivo | `Deriv.compose` |
| Corolario 19.6.3 — Composición con imagen interior contenida en el dominio exterior | `Deriv.compose_all` |
| Proposición 19.6.4 — La acumulación del dominio efectivo no se hereda automáticamente | `isolated_composition` |
| Corolario 19.6.5 — Derivada de una composición racional cuadrática | `rational_square` |
| Proposición 19.7.1 — Construcción tipada de la inversa y acumulación de la imagen | `inverseReal`, `inverse_left`, `inverse_right`, `image_acc` |
| Teorema 19.7.2 — Derivación de la inversa bajo continuidad y derivada no nula | `inverse_deriv` |
| Proposición 19.7.3 — Una biyección continua desde un compacto tiene inversa continua | `inverse_cont` |
| Corolario 19.7.4 — Derivada de la inversa sobre un compacto | `inverse_compact_deriv` |
| Proposición 19.7.5 — Necesidad de las hipótesis: dos contraejemplos | `inverse_discontinuous`, `compact_counterexample` |
| Definición 19.8.1 — Derivabilidad por la izquierda y por la derecha | `LeftDeriv`, `RightDeriv` |
| Proposición 19.8.2 — Criterios cuantificados y unicidad lateral | `left_deriv_iff`, `right_deriv_iff`, `LeftDeriv.unique`, `RightDeriv.unique` |
| Notación 19.8.3 — Derivadas laterales | `LeftDeriv`, `RightDeriv` |
| Teorema 19.8.4 — Reconstrucción de la derivada desde los lados activos | `active_derivatives` |
| Corolario 19.8.5 — Extremos e interior de un intervalo cerrado no degenerado | `derivative_endpoints` |
| Proposición 19.8.6 — Una derivada lateral implica continuidad desde ese lado | `side_cont` |
| Proposición 19.8.7 — Dos pendientes laterales distintas y efecto de la restricción | `mag_sides`, `mag_restricted` |

La [auditoría](../tests/Chapter19Audit.lean) comprueba dependencias y axiomas de los módulos del capítulo.
