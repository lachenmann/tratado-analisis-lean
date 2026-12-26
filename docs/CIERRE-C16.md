# Capítulo 16 · Límites de funciones

El cotejo reúne las 40 entradas de §§16.1–16.6 de la [edición publicada](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-16-limites-de-funciones.html). Los siete archivos `_tratado-cap16-00.md` a `_tratado-cap16-06.md` corresponden a la [revisión del manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos). Tras la introducción de §16.0 hay 7 definiciones, 6 lemas, 7 proposiciones, 14 teoremas, 5 corolarios y una notación.

La [interfaz pública](../TratadoAnalisis/Chapter16/FunctionLimits.lean) reúne 20 módulos. El siguiente ejemplo muestra cómo la hipótesis sobre el límite del denominador garantiza la acumulación en el dominio del cociente.

```lean
import TratadoAnalisis.Chapter16.FunctionLimits

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter15 TratadoAnalisis.Chapter16

example {F : OrderedFieldData} {D : Set (El F)} {a L M : El F}
    {f g : RFun D} (hf : HasLimit f a L) (hg : HasLimit g a M) (m : M ≠ 0) :
    a ∈ derived (nonzeroDomain g) ∧ HasLimit (quotientFun f g) a (L * recip M m) :=
  ⟨hg.acc_nonzero m, hf.quotient hg m⟩
```

## Dominios y supuestos

- Se conserva el cuerpo ordenado del [capítulo 12](CIERRE-C12.md), con las sucesiones del [capítulo 13](CIERRE-C13.md) y la topología del [capítulo 15](CIERRE-C15.md). Un argumento de tipo `Point D` lleva su prueba de pertenencia. Cada `f : RFun D` tiene un único triple de dominio `encode D` y codominio `F.S`. Las funciones `funTriple` y `readFun` permiten pasar de una presentación a la otra.
- `Near D a P` expresa que la propiedad vale en alguna bola perforada relativa al dominio. `HasLimit f a L` incluye la acumulación de `D` en `a`. Así se descarta el límite vacío en puntos aislados y se permite aproximar un punto ajeno al dominio. Los límites laterales usan esta misma definición sobre las respectivas restricciones.
- Para componer con una función de dominio `E`, se toma la preimagen `effective f E`. En §16.4.6 la hipótesis interior es `HasLimit (innerFun f E) a b`. La función restringida puede tener límite aunque la original tenga un salto. La prueba de `effective_example` lo verifica para una rama de valor cero y otra de valor dos.
- `Direction.pos` y `Direction.neg` indican signos. El primer signo de `InfiniteTail` determina la cola del argumento y el segundo, la de los valores. La transformación por el recíproco de §16.6.8 lleva ambas colas al lado derecho de cero, con dominio explícito.

## Alcance del criterio secuencial

La implicación directa vale en todo cuerpo ordenado. Para la recíproca se supone acumulación. Con tercero excluido explícito (`em`) y completitud (`C`), el fallo del límite da una familia de conjuntos no vacíos de infractores.

| Datos para seleccionar puntos | Resultado |
|---|---|
| Enumeración con imagen exactamente igual al dominio | El mínimo índice infractor para cada radio determina una sucesión admisible. La selección es lógica y no presupone pertenencia decidible. |
| Copia racional canónica | La enumeración del capítulo 15 da la equivalencia sin hipótesis de elección numerable. Se aplica al ejemplo de la función signo. |
| Dominio arbitrario | El teorema `countable_choice_criterion` recibe `CountableChoice F` como argumento. |

Las leyes algebraicas, de orden y de composición se demuestran directamente a partir de estimaciones locales. No dependen de la recíproca del criterio secuencial.

## Correspondencia por entrada

Las declaraciones de la tabla pertenecen a `TratadoAnalisis.Chapter16`.

## §16.1 · Dominio, definición del límite y unicidad

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Lema 16.1.1 | [Finite](../TratadoAnalisis/Chapter16/Finite.lean) · `punctured_acc` | Acumular equivale a hallar puntos del dominio a distancia positiva menor que cada radio dado. |
| Definición 16.1.2 | [Core](../TratadoAnalisis/Chapter16/Core.lean) · `Point`, `RFun`, `Near`, `HasLimit`, `limit_const`, `limit_id`<br>[Finite](../TratadoAnalisis/Chapter16/Finite.lean) · `near_iff`, `limit_iff`, `no_limit_isolated` | Definición con acumulación, versión con radios reales positivos y exclusión de los puntos aislados. |
| Proposición 16.1.3 | [Graphs](../TratadoAnalisis/Chapter16/Graphs.lean) · `funTriple_unique`, `read_triple`, `triple_read`, `punctured`, `image_ball_iff`, `limit_image_iff`<br>[Finite](../TratadoAnalisis/Chapter16/Finite.lean) · `triple_limit_iff` | La imagen de cada bola perforada suficientemente pequeña está contenida en la bola de llegada. El criterio admite un triple arbitrario. |
| Teorema 16.1.4 | [Core](../TratadoAnalisis/Chapter16/Core.lean) · `Near.and`, `Near.witness`, `HasLimit.unique` | Dos estimaciones se aplican a un mismo punto gracias a la acumulación. |
| Proposición 16.1.5 | [Core](../TratadoAnalisis/Chapter16/Core.lean) · `HasLimit.restrict`, `HasLimit.congr`, `local_iff`, `change_point`<br>[Finite](../TratadoAnalisis/Chapter16/Finite.lean) · `punctured_local`<br>[Center](../TratadoAnalisis/Chapter16/Center.lean) · `changed_value`, `changed_limit` | La igualdad local perforada conserva el límite. El ejemplo vale uno en cero y tiene límite cero. |

## §16.2 · Criterio secuencial y alcance fundacional

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Proposición 16.2.1 | [Sequential](../TratadoAnalisis/Chapter16/Sequential.lean) · `Admissible`, `mapSeq`, `SequentialLimit`, `HasLimit.sequential`<br>[SequenceGraphs](../TratadoAnalisis/Chapter16/SequenceGraphs.lean) · `seqInto_function`, `mapSeq_triple`, `admissible_graph`, `sequential_graph` | Las imágenes de toda sucesión admisible convergen. La formulación con grafos usa la composición de triples. |
| Lema 16.2.2 | [Sequential](../TratadoAnalisis/Chapter16/Sequential.lean) · `violators`, `violators_family`, `violations_of_failure`, `failure_iff` | Una tolerancia fija determina un conjunto no vacío de infractores en cada escala. |
| Teorema 16.2.3 | [Sequential](../TratadoAnalisis/Chapter16/Sequential.lean) · `first_violators`, `violators_admissible`, `enumerated_counterexample`, `enumerated_criterion` | Una enumeración suministra los primeros índices infractores y con ellos una sucesión que refuta el límite propuesto. |
| Teorema 16.2.4 | [Sequential](../TratadoAnalisis/Chapter16/Sequential.lean) · `countable_choice_criterion` | La hipótesis explícita de elección numerable se aplica a la familia de infractores. |
| Corolario 16.2.5 | [Sequential](../TratadoAnalisis/Chapter16/Sequential.lean) · `rational_criterion`<br>[RationalSign](../TratadoAnalisis/Chapter16/RationalSign.lean) · `rational_neighbors`, `rational_acc`, `rationalSign_no_limit`, `rationalSign_counterexample` | La enumeración racional permite aplicar §16.2.3. La función signo sobre los racionales carece de límite en cero. |

## §16.3 · Álgebra y orden de límites finitos

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Lema 16.3.1 | [Algebra](../TratadoAnalisis/Chapter16/Algebra.lean) · `HasLimit.bounded` | La tolerancia uno proporciona una cota positiva local para el módulo. |
| Proposición 16.3.2 | [Algebra](../TratadoAnalisis/Chapter16/Algebra.lean) · `addFun`, `subFun`, `scaleFun`, `mulFun`, `absFun`<br>[Quotient](../TratadoAnalisis/Chapter16/Quotient.lean) · `nonzeroDomain`, `mem_nonzero`, `nonzero_zero`, `reciprocalFun`, `quotientFun`, `reciprocal_value`, `quotient_value`, `reciprocal_unique`, `quotient_unique`<br>[FunctionLimits](../TratadoAnalisis/Chapter16/FunctionLimits.lean) · `Represents`, `operation_graphs` | Existencia y unicidad de los siete triples. El recíproco y el cociente se definen exactamente donde el denominador es distinto de cero. |
| Teorema 16.3.3 | [Algebra](../TratadoAnalisis/Chapter16/Algebra.lean) · `HasLimit.add`, `HasLimit.neg`, `HasLimit.sub`, `HasLimit.scale` | Suma, opuesto, resta y producto por un escalar arbitrario. |
| Teorema 16.3.4 | [Algebra](../TratadoAnalisis/Chapter16/Algebra.lean) · `bounded_product_error`, `HasLimit.mul`, `HasLimit.absolute` | Control del producto por acotación local y del valor absoluto por la desigualdad triangular inversa. |
| Lema 16.3.5 | [Quotient](../TratadoAnalisis/Chapter16/Quotient.lean) · `HasLimit.separated`, `HasLimit.nonzero`, `HasLimit.near_nonzeroDomain` | Si el límite del denominador es distinto de cero, su módulo supera localmente la mitad del módulo de ese límite. |
| Teorema 16.3.6 | [Quotient](../TratadoAnalisis/Chapter16/Quotient.lean) · `HasLimit.acc_nonzero`, `reciprocal_error`, `HasLimit.reciprocal`, `HasLimit.quotient` | El dominio restringido sigue acumulando en el mismo punto y admite las reglas del recíproco y el cociente. |
| Teorema 16.3.7 | [Algebra](../TratadoAnalisis/Chapter16/Algebra.lean) · `HasLimit.above`, `HasLimit.below`, `HasLimit.separate`, `HasLimit.order`, `strict_order_example` | La separación estricta de límites se transmite localmente. En sentido inverso el cero y el valor absoluto ilustran la pérdida de la desigualdad estricta. |
| Corolario 16.3.8 | [Algebra](../TratadoAnalisis/Chapter16/Algebra.lean) · `HasLimit.squeeze` | Una función entre dos cotas locales con límite común tiene ese mismo límite. |

## §16.4 · Composición de funciones y el valor en el punto intermedio

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Proposición 16.4.1 | [Composition](../TratadoAnalisis/Chapter16/Composition.lean) · `effective`, `effective_preimage`, `innerFun`, `inner_typed`, `composeFun`, `compose_triple`<br>[Center](../TratadoAnalisis/Chapter16/Center.lean) · `effective_all`, `empty_effective` | Preimagen conjuntista, restricción, cambio de codominio y composición. El dominio efectivo puede ser vacío. |
| Lema 16.4.2 | [Composition](../TratadoAnalisis/Chapter16/Composition.lean) · `CenterValue`, `FullControl`, `full_of_center`, `center_iff` | El control exterior incluye el centro si y solo si este queda fuera del dominio o su valor coincide con el límite. |
| Teorema 16.4.3 | [Composition](../TratadoAnalisis/Chapter16/Composition.lean) · `Avoids`, `compose_avoiding` | La evitación local del valor intermedio permite aplicar la estimación exterior perforada. |
| Teorema 16.4.4 | [Composition](../TratadoAnalisis/Chapter16/Composition.lean) · `compose_center` | Si el valor exterior coincide con el límite, se admiten visitas al centro. |
| Teorema 16.4.5 | [Composition](../TratadoAnalisis/Chapter16/Composition.lean) · `avoid_of_mismatch`, `mismatch_iff`<br>[Center](../TratadoAnalisis/Chapter16/Center.lean) · `composition_counterexample` | Si el valor exterior difiere del límite, la evitación es necesaria. La composición con la constante cero da el contraejemplo. |
| Corolario 16.4.6 | [Composition](../TratadoAnalisis/Chapter16/Composition.lean) · `composition_iff`<br>[Center](../TratadoAnalisis/Chapter16/Center.lean) · `direct_iff`<br>[EffectiveExample](../TratadoAnalisis/Chapter16/EffectiveExample.lean) · `jump_effective`, `jump_restricted`, `effective_example` | Disyunción exacta bajo el límite interior restringido al dominio efectivo y especialización al caso de composición sobre todo el dominio. |

## §16.5 · Límites laterales y reconstrucción del límite bilateral

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 16.5.1 | [Lateral](../TratadoAnalisis/Chapter16/Lateral.lean) · `leftDomain`, `rightDomain`, `left_sub`, `right_sub`, `sides_union`, `sides_disjoint`, `sides_exclude` | Las dos partes son disjuntas y su unión es el dominio perforado. |
| Lema 16.5.2 | [Lateral](../TratadoAnalisis/Chapter16/Lateral.lean) · `accumulation_sides`, `right_acc_example` | La acumulación equivale a la disyunción de las dos acumulaciones laterales. Puede darse solo la derecha. |
| Definición 16.5.3 | [Lateral](../TratadoAnalisis/Chapter16/Lateral.lean) · `LeftLimit`, `RightLimit` | Límites de las restricciones, con la acumulación lateral incluida. |
| Proposición 16.5.4 | [Lateral](../TratadoAnalisis/Chapter16/Lateral.lean) · `left_distance`, `right_distance`, `left_iff`, `right_iff`, `LeftLimit.unique`, `RightLimit.unique` | Distancias a cada lado, caracterizaciones con radios positivos y unicidad. |
| Teorema 16.5.5 | [Lateral](../TratadoAnalisis/Chapter16/Lateral.lean) · `both_sides` | Cuando ambos lados acumulan, el límite equivale a los dos límites laterales con igual valor. |
| Teorema 16.5.6 | [Lateral](../TratadoAnalisis/Chapter16/Lateral.lean) · `near_of_active`, `active_sides`, `left_only`, `right_only` | Se exige el límite en cada lado que acumula. Los lados restantes se excluyen reduciendo el radio. |
| Corolario 16.5.7 | [Branches](../TratadoAnalisis/Chapter16/Branches.lean) · `branches_iff`, `jump_example`, `jump_change_point`<br>[Pieces](../TratadoAnalisis/Chapter16/Pieces.lean) · `piece`, `piece_yes`, `piece_no` | Compatibilidad de las ramas. Los límites cero y dos impiden el límite bilateral incluso tras cambiar el valor central. |

## §16.6 · Límites infinitos y límites en infinito

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 16.6.1 | [Infinity](../TratadoAnalisis/Chapter16/Infinity.lean) · `Direction`, `Beyond`, `Unbounded`, `unbounded_above_iff`, `unbounded_below_iff`<br>[TailSides](../TratadoAnalisis/Chapter16/TailSides.lean) · `bounded_interval`<br>[Numerals](../TratadoAnalisis/Chapter16/Numerals.lean) · `numerals_unbounded`, `numerals_no_acc` | Las dos condiciones de no acotación equivalen a la ausencia de la cota correspondiente. El intervalo abierto unidad y los naturales separan acumulación y no acotación. |
| Definición 16.6.2 | [Infinity](../TratadoAnalisis/Chapter16/Infinity.lean) · `InfiniteAt`<br>[TailSides](../TratadoAnalisis/Chapter16/TailSides.lean) · `LeftInfinite`, `RightInfinite` | Para cada umbral de llegada se exige control en una bola perforada, con acumulación en el punto. |
| Definición 16.6.3 | [Infinity](../TratadoAnalisis/Chapter16/Infinity.lean) · `AtTail`, `LimitTail` | Para cada tolerancia se exige control en una cola del dominio no acotado en la dirección indicada. |
| Definición 16.6.4 | [Infinity](../TratadoAnalisis/Chapter16/Infinity.lean) · `InfiniteTail` | Cada umbral de llegada se supera en la dirección indicada sobre una cola de entrada. |
| Notación 16.6.5 | [Infinity](../TratadoAnalisis/Chapter16/Infinity.lean) · `Direction`, `Beyond`, `InfiniteAt`, `LimitTail`, `InfiniteTail` | Los parámetros de signo representan las escrituras del texto sin añadir elementos al cuerpo. |
| Teorema 16.6.6 | [Core](../TratadoAnalisis/Chapter16/Core.lean) · `HasLimit.unique`<br>[Infinity](../TratadoAnalisis/Chapter16/Infinity.lean) · `LimitTail.unique`, `HasLimit.not_infinite`, `LimitTail.not_infinite`, `infinite_at_incompatible`, `infinite_tail_incompatible` | Unicidad finita e incompatibilidad entre límites finitos e infinitos y entre signos opuestos para una misma aproximación. |
| Proposición 16.6.7 | [Infinity](../TratadoAnalisis/Chapter16/Infinity.lean) · `infinite_at_congr`, `limit_tail_congr`, `infinite_tail_congr` | Estabilidad bajo igualdad en una bola perforada o en una cola. |
| Teorema 16.6.8 | [Inversion](../TratadoAnalisis/Chapter16/Inversion.lean) · `inverseDomain`, `inverse_formula`, `inversePoint`, `invertArg`, `inverse_small`, `inverse_acc`, `tail_iff_near`, `limit_tail_iff_zero`, `infinite_tail_iff_zero`<br>[TailSides](../TratadoAnalisis/Chapter16/TailSides.lean) · `tail_right_limit`, `tail_right_infinite` | Mediante el cambio de variable por el recíproco con el signo adecuado, cada cola se reduce a la aproximación por la derecha en cero. |
| Corolario 16.6.9 | [Reciprocal](../TratadoAnalisis/Chapter16/Reciprocal.lean) · `ray`, `rayRecip`, `ray_unbounded`, `ray_acc`, `reciprocal_at_zero`, `reciprocal_at_infinity`<br>[TailSides](../TratadoAnalisis/Chapter16/TailSides.lean) · `reciprocal_limits` | Los cuatro límites del recíproco en las dos semirrectas, cerca de cero y en infinito. |

## Verificación

La [auditoría](../tests/Chapter16Audit.lean) reúne 37 ejemplos, incluidos los del signo racional en las completaciones de Dedekind y de Cauchy. Inspecciona las dependencias de las firmas y las pruebas, incluida la obtención de los selectores y los cambios de dominio. La única dependencia admitida de la biblioteca de Cauchy en los módulos generales es la enumeración racional.

Los 20 módulos contienen **241 declaraciones públicas** (182 teoremas, 56 definiciones, 2 abreviaturas y un tipo inductivo). La auditoría recorre 271 declaraciones al incluir las privadas y generadas. Los únicos axiomas admitidos son `propext` y `Quot.sound`. El [verificador acumulativo](../scripts/check_release_v020.py) comprueba el inventario del capítulo y conserva la comprobación de las 1.230 huellas históricas de v0.2.0.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter16Audit.lean
python3 scripts/check_release_v020.py
```
