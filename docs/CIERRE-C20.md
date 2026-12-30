# Capítulo 20 · Teoremas del valor medio y fórmula de Taylor

La [interfaz](../TratadoAnalisis/Chapter20/MeanValue.lean) reúne las 39 entradas de las ocho secciones del [manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos), en los archivos `_tratado-cap20-01.md` a `_tratado-cap20-08.md`. Las declaraciones pertenecen a `TratadoAnalisis.Chapter20`.

```lean
import TratadoAnalisis.Chapter20.MeanValue

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter15 TratadoAnalisis.Chapter16
open TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter19 TratadoAnalisis.Chapter20

example {F : OrderedFieldData} (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    {a b L : El F} {f : RFun (closedSegment a b)} (hf : Cont f) (hd : InteriorDiff f)
    (hL : 0 ≤ L) (hb : AllDeriv f (fun t => mag t ≤ L)) : Uniform f :=
  (bounded_deriv_lipschitz em C hf hd hL hb).uniform
```

## Qué derivada se compara

La derivada relativa `Deriv f p d` del capítulo 19 lleva la pertenencia del centro al dominio y exige acumulación. En un segmento, `InteriorDiff f` pide existencia de una derivada en cada punto interior. `AllDeriv f P` afirma que cada uno de esos valores satisface `P`. Se comparan derivadas existentes sin seleccionar a la vez todos los puntos del valor medio.

Al restringir a un subsegmento primero se deriva la restricción. En los puntos interiores, `recover_deriv` devuelve el valor al dominio original por unicidad. Así, el punto de Lagrange entre dos argumentos permite comparar valores y acotar oscilaciones de la función dada.

## Correspondencia por entrada

| Entrada | Módulo y declaraciones | Alcance |
|---|---|---|
| 20.1.1 | [Fermat](../TratadoAnalisis/Chapter20/Fermat.lean) · `LocalMin`, `LocalMax`, `StrictLocalMin`, `StrictLocalMax`, `LocalExtreme` | Extremos ordinarios y estrictos relativos al dominio. |
| 20.1.2 | [Fermat](../TratadoAnalisis/Chapter20/Fermat.lean) · `interior_sides`, `segment_interior`, `segment_acc` | Acumulación desde ambos lados por bolas. |
| 20.1.3 | [Fermat](../TratadoAnalisis/Chapter20/Fermat.lean) · `min_left`, `min_right`, `max_left`, `max_right` | Cuatro desigualdades para los límites laterales de la pendiente. |
| 20.1.4 | [Fermat](../TratadoAnalisis/Chapter20/Fermat.lean) · `fermat` | Las dos restricciones fuerzan la derivada nula. |
| 20.1.5 | [Fermat](../TratadoAnalisis/Chapter20/Fermat.lean) · `GlobalExtreme`, `fermat_segment` | Extremo global interior del segmento. |
| 20.1.6 | [Examples](../TratadoAnalisis/Chapter20/Examples.lean) · `endpoint_derivatives`, `cube_derivative`, `cube_not_extreme` | Inclusión en [0,1] y cubo en el origen. |
| 20.2.1 | [Rolle](../TratadoAnalisis/Chapter20/Rolle.lean) · `nonconstant_interior_extreme`, `interior_extreme` | Weierstrass y separación del caso constante. |
| 20.2.2 | [Rolle](../TratadoAnalisis/Chapter20/Rolle.lean) · `InteriorDiff`, `rolle` | Existencia de un punto interior con derivada cero. |
| 20.2.3 | [Rolle](../TratadoAnalisis/Chapter20/Rolle.lean) · `rolle_zeros`, `rolle_sub` | Dos ceros y formulación sobre subintervalos. |
| 20.2.4 | [Examples](../TratadoAnalisis/Chapter20/Examples.lean) · `dropped_ends`, `dropped_not_cont`, `dropped_no_zero`, `cusp_endpoints`, `cusp_no_zero`, `identity_no_zero` | Salto en uno, valor absoluto centrado en 1/2 e inclusión. |
| 20.3.1 | [Lagrange](../TratadoAnalisis/Chapter20/Lagrange.lean) · `secantSlope`, `secant`, `secant_affine`, `secant_zeros`, `secant_cont`, `secant_deriv` | Sustracción de la secante con los tipos del intervalo. |
| 20.3.2 | [Lagrange](../TratadoAnalisis/Chapter20/Lagrange.lean) · `lagrange` | Valor del cociente e igualdad de incrementos en el mismo punto. |
| 20.3.3 | [Lagrange](../TratadoAnalisis/Chapter20/Lagrange.lean) · `lagrange_sub`, `mean_increment` | Recuperación de la derivada de la función original. |
| 20.4.1 | [Cauchy](../TratadoAnalisis/Chapter20/Cauchy.lean) · `crossFun`, `cross_endpoints`, `cross_cont`, `cross_deriv` | Diferencia de funciones escaladas por los incrementos cruzados. |
| 20.4.2 | [Cauchy](../TratadoAnalisis/Chapter20/Cauchy.lean) · `cauchy_mean` | La forma multiplicativa admite ambos incrementos nulos. |
| 20.4.3 | [Cauchy](../TratadoAnalisis/Chapter20/Cauchy.lean) · `cauchy_quotient` | Rolle garantiza que el incremento del denominador es distinto de cero. |
| 20.5.1 | [Monotone](../TratadoAnalisis/Chapter20/Monotone.lean) · `Nondecreasing`, `Nonincreasing`, `Increasing`, `Decreasing`, `MonotoneFun`, `StrictMonotoneFun` | Comparaciones sobre cualquier dominio. |
| 20.5.2 | [Monotone](../TratadoAnalisis/Chapter20/Monotone.lean) · `increment_sign`, `monotonicity` | Las cuatro implicaciones del signo al orden. |
| 20.5.3 | [Monotone](../TratadoAnalisis/Chapter20/Monotone.lean) · `nondecreasing_deriv`, `nonincreasing_deriv` | El límite de las pendientes derechas conserva el orden. |
| 20.5.4 | [Monotone](../TratadoAnalisis/Chapter20/Monotone.lean) · `zero_iff_constant` | Equivalencia con constancia. |
| 20.5.5 | [Monotone](../TratadoAnalisis/Chapter20/Monotone.lean) · `SomeDerivBetween`, `increasing_iff`, `decreasing_iff` | La condición estricta requiere un testigo en cada subintervalo. |
| 20.6.1 | [Lipschitz](../TratadoAnalisis/Chapter20/Lipschitz.lean) · `LipschitzWith`, `Lipschitz`, `LipschitzWith.zero` | Constante no negativa, incluido el caso cero. |
| 20.6.2 | [Lipschitz](../TratadoAnalisis/Chapter20/Lipschitz.lean) · `increment_bounds` | Dos cotas del valor derivado se transfieren al incremento. |
| 20.6.3 | [Lipschitz](../TratadoAnalisis/Chapter20/Lipschitz.lean) · `bounded_deriv_lipschitz` | La misma constante controla cualquier par de argumentos. |
| 20.6.4 | [Lipschitz](../TratadoAnalisis/Chapter20/Lipschitz.lean) · `LipschitzWith.uniform`, `LipschitzWith.oscillation`, `LipschitzWith.endpoint` | Uniformidad, oscilación y cota desde el extremo izquierdo. |
| 20.6.5 | [Lipschitz](../TratadoAnalisis/Chapter20/Lipschitz.lean) · `LipschitzWith.deriv_bound`, `lipschitz_iff` | Necesidad sobre dominio arbitrario e ida y vuelta en segmentos. En Examples, `cusp_lipschitz` y `cusp_not_derivable` prueban el límite del recíproco. |
| 20.7.1 | [Darboux](../TratadoAnalisis/Chapter20/Darboux.lean) · `oriented_zero`, `opposite_deriv_zero` | Extremo interior forzado por los signos de borde. |
| 20.7.2 | [Darboux](../TratadoAnalisis/Chapter20/Darboux.lean) · `deriv_tilt`, `darboux_segment`, `darboux` | Valor intermedio de la derivada sin hipótesis de continuidad de esta. |
| 20.7.3 | [Darboux](../TratadoAnalisis/Chapter20/Darboux.lean) · `nonvanishing_sign` | Signo constante y monotonía estricta. |
| 20.7.4 | [Discontinuous](../TratadoAnalisis/Chapter20/Discontinuous.lean) · `steep_point`, `discontinuous_derivative` | Una derivada discontinua en cero sobre [−1,1]. |
| 20.8.1 | [TaylorPieces](../TratadoAnalisis/Chapter20/TaylorPieces.lean) · `fac`, `fac_unique` | Recursión natural y unicidad. |
| 20.8.2 | [TaylorPieces](../TratadoAnalisis/Chapter20/TaylorPieces.lean) · `facReal`, `invFac` | Numeral real del factorial y su recíproco. |
| 20.8.3 | [TaylorPieces](../TratadoAnalisis/Chapter20/TaylorPieces.lean) · `fac_pos`, `fac_zero`, `fac_step`, `fac_positive`, `invFac_step` | Positividad y recurrencia. |
| 20.8.4 | [TaylorPieces](../TratadoAnalisis/Chapter20/TaylorPieces.lean) · `DiffChain`, `extendChain`, `extendChain_value` | Familia suministrada, con continuidad hasta los extremos. |
| 20.8.5 | [TaylorPieces](../TratadoAnalisis/Chapter20/TaylorPieces.lean) · `taylorCoeffs`, `taylorPiece`, `taylorPolynomial`, `taylor_polynomial_value` | Identidad con el polinomio de §17.5 evaluado después de trasladar el centro. |
| 20.8.6 | [TaylorPieces](../TratadoAnalisis/Chapter20/TaylorPieces.lean) · `dividedPower`, `divided_power_deriv`, `piece_cont`, `piece_deriv`, `taylor_center` | Derivación de potencias divididas y de las piezas obtenidas al desplazar la cadena. |
| 20.8.7 | [Taylor](../TratadoAnalisis/Chapter20/Taylor.lean) · `auxiliary`, `iterated_rolle`, `taylor_lagrange` | Punto intermedio para cualquiera de los dos órdenes de los argumentos. |
| 20.8.8 | [Remainder](../TratadoAnalisis/Chapter20/Remainder.lean) · `taylor_bound` | Cota del resto en todo el segmento, incluido el centro. |
| 20.8.9 | [Remainder](../TratadoAnalisis/Chapter20/Remainder.lean) · `peano_identity`, `taylor_peano` | Estimación relativa al dominio para orden positivo sin una derivada adicional. |

## Dos detalles de las demostraciones

En §20.7.4, [Mesh](../TratadoAnalisis/Chapter20/Mesh.lean) usa la escala de §15.8. La celda de índice Lean `n` corresponde al índice `n+1` del manuscrito. La regla `ridge_rule` da un único valor incluso en un extremo compartido. [Ridge](../TratadoAnalisis/Chapter20/Ridge.lean) pega las derivadas nulas en esos extremos y usa la cota por el ancho de la celda para probar la derivabilidad en cero. Para exhibir derivadas alejadas de cero, `steep_point` aplica Lagrange entre el extremo izquierdo y el punto medio. La altura en el punto medio dividida por el ancho da una cota inferior positiva común. Este argumento alternativo evita calcular la derivada en el primer cuarto de cada celda.

En §20.8 se usan potencias divididas por su propio factorial. La función auxiliar resta a la función inicial el polinomio de Taylor y un múltiplo de la potencia dividida de orden siguiente. Esta normalización absorbe el factor constante de las piezas auxiliares del manuscrito. Una aplicación de Rolle rebaja el orden en uno. Para Peano se usa la identidad de Lagrange del orden anterior y la continuidad del último término suministrado. La fórmula es finita y admite centros en ambos extremos.
