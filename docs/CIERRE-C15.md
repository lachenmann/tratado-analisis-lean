# Capítulo 15 · Topología de la recta real

El capítulo tiene 79 entradas numeradas en §§15.1–15.9 de la [edición publicada](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-15-topologia-de-la-recta-real.html). El cotejo usa los diez archivos `_tratado-cap15-00.md` a `_tratado-cap15-09.md` de la [revisión del manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos). Se incluyen 18 definiciones, 34 proposiciones, 21 teoremas, 4 corolarios y 2 lemas. La introducción §15.0 explica el paso de la convergencia a las vecindades.

La [interfaz pública](../TratadoAnalisis/Chapter15/RealTopology.lean) reúne los 21 módulos. Este ejemplo da la frontera de un intervalo semiabierto.

```lean
import TratadoAnalisis.Chapter15.RealTopology

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter15

example {F : OrderedFieldData} (em : ∀ p : Prop, p ∨ ¬p)
    {x y : El F} (h : x < y) : frontier (leftHalf x y) = {x, y} :=
  (left_interval em h).2.2
```

## Representación y supuestos

- El portador `F.S` y sus operaciones proceden del [capítulo 12](CIERRE-C12.md). Un punto `x : El F` contiene el conjunto original y su prueba de pertenencia. Los radios `r : Rad F` incluyen la prueba de positividad. Las bolas usan el valor absoluto de la diferencia del [capítulo 13](CIERRE-C13.md).
- Para trabajar punto a punto se usa `Set (El F)`. En [Subsets](../TratadoAnalisis/Chapter15/Subsets.lean), `encode` realiza cada predicado por separación en el portador. Las igualdades `decode_encode` y `encode_decode` establecen la correspondencia en ambos sentidos. `topology_operators` verifica los seis grafos totales sobre el conjunto potencia y sus valores.
- [Families](../TratadoAnalisis/Chapter15/Families.lean) identifica las operaciones indexadas con los triples de §0.6.16, incluidos los índices vacíos. Las operaciones finitas se prueban por inducción sobre listas. La inclusión propia `ProperSub A B` significa `A ⊆ B ∧ ¬ B ⊆ A`. Esta fórmula evita importar elección mediante la estructura de orden de los conjuntos.
- La hipótesis `em` expresa tercero excluido. La completitud `C : Complete F` interviene en la escala de radios, el encajamiento y la densidad racional. Las leyes locales de bolas e intervalos son válidas en el cuerpo ordenado sin suponer completitud.

## Sucesiones y elección

[SequenceGraphs](../TratadoAnalisis/Chapter15/SequenceGraphs.lean) identifica el recorrido de una sucesión con la imagen de su grafo e intercambia familias sobre los naturales y sobre ω. La expresión `Enumerates e A` afirma que la imagen de `e` es exactamente `A`. Para extraer una sucesión de aproximantes basta incluso con tener enumerado un conjunto que contenga a `A`.

| Datos disponibles | Conclusión |
|---|---|
| Sucesión convergente con términos en el conjunto | Su límite pertenece a la clausura. Una sucesión que evita el límite da acumulación. |
| Enumeración del conjunto o de un superconjunto | El primer índice admisible en cada bola produce aproximantes. Se cubre también el conjunto privado del punto de acumulación. |
| Conjunto abierto | Los aproximantes se toman en la copia racional del abierto. La búsqueda por índice mínimo es una definición lógica, sin exigir decidibilidad de la pertenencia. |
| Dos subconjuntos enumerados densos en sus respectivos lados | La frontera equivale a la existencia de dos sucesiones convergentes al mismo punto, una en cada lado. |
| Hipótesis adicional `CountableChoice F` | §15.8.9 da las equivalencias generales. `countable_choice_iff` identifica el principio con su enunciado sobre triples y `under_countable_choice` lo recibe como argumento. |

La prueba de §15.9.9 obtiene un irracional aplicando §15.8.10 a la lista racional. Es una prueba alternativa al transporte desde la cortadura de Dedekind del manuscrito. Una traslación de la copia racional proporciona un subconjunto enumerado denso del complemento. En particular, `rational_sides` realiza el caso de §15.8.11 en todos los puntos de la recta.

## Correspondencia por entrada

Las declaraciones pertenecen a `TratadoAnalisis.Chapter15`. Cada enlace lleva al módulo que contiene las definiciones o pruebas indicadas.

## §15.1 · Bolas abiertas y vecindades

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 15.1.1 | [Balls](../TratadoAnalisis/Chapter15/Balls.lean) · `Rad`, `ball`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `encoded_ball` | Cada bola es una parte determinada por una desigualdad estricta con radio positivo. |
| Proposición 15.1.2 | [Balls](../TratadoAnalisis/Chapter15/Balls.lean) · `ball_segment`, `center`, `smaller_ball` | Intervalo centrado, pertenencia del centro y monotonía respecto del radio. |
| Proposición 15.1.3 | [Balls](../TratadoAnalisis/Chapter15/Balls.lean) · `subball` | El radio interior es la diferencia entre el radio original y la distancia al centro. |
| Definición 15.1.4 | [Balls](../TratadoAnalisis/Chapter15/Balls.lean) · `Neighbor`<br>[Subsets](../TratadoAnalisis/Chapter15/Subsets.lean) · `family`, `mem_family` | Una vecindad contiene una bola. Para un punto fijo, el predicado de vecindad separa una familia de partes. |
| Proposición 15.1.5 | [Balls](../TratadoAnalisis/Chapter15/Balls.lean) · `ball_neighbor`, `neighbor_mem`, `neighbor_mono`, `neighbor_inter` | Las bolas son vecindades. Se conservan al ampliar el conjunto y al tomar intersecciones binarias. |

## §15.2 · Puntos interiores y conjuntos abiertos

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 15.2.1 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `interior_iff`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `encoded_interior` | El punto admite una bola contenida en el conjunto. |
| Definición 15.2.2 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `interior`<br>[Subsets](../TratadoAnalisis/Chapter15/Subsets.lean) · `onParts`, `parts_function`, `parts_apply` | La operación total de interior tiene un grafo sobre la potencia del portador. |
| Proposición 15.2.3 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `interior_iff`, `interior_sub` | La condición de vecindad ya implica pertenencia al conjunto. |
| Definición 15.2.4 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `OpenSet` | Se exige la condición local en cada punto del conjunto. |
| Teorema 15.2.5 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `open_ball`<br>[Balls](../TratadoAnalisis/Chapter15/Balls.lean) · `subball` | El margen positivo de §15.1.3 prueba la apertura de las bolas. |
| Proposición 15.2.6 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `open_iff` | Los abiertos son exactamente los puntos fijos del interior. |
| Teorema 15.2.7 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `open_empty`, `open_all`, `open_unionOf`, `open_inter`, `open_finiteInter`<br>[Families](../TratadoAnalisis/Chapter15/Families.lean) · `indexed_open` | Uniones arbitrarias e intersecciones finitas, incluida la intersección vacía relativa a la recta. |
| Teorema 15.2.8 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `open_interior`, `interior_sub`, `greatest_open` | El interior es el mayor abierto contenido en la parte dada. |
| Proposición 15.2.9 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `open_segment`, `not_open_single`, `interior_single` | El intervalo abierto es abierto y el singleton tiene interior vacío. |

## §15.3 · Puntos exteriores y conjuntos cerrados

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 15.3.1 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `exterior_iff` | Existe una bola con intersección vacía con el conjunto. |
| Definición 15.3.2 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `exterior`, `exterior_sub`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `topology_operators` | El exterior queda contenido en el complemento y determina una operación total. |
| Proposición 15.3.3 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `exterior_interior`, `open_exterior` | El exterior es el interior del complemento y es abierto. |
| Proposición 15.3.4 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `exterior_disjoint`, `exterior_separated`, `exterior_anti` | El exterior es disjunto del conjunto y de su interior, e invierte inclusiones. |
| Definición 15.3.5 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `ClosedSet` | Se define por apertura del complemento. |
| Proposición 15.3.6 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `closed_iff_exterior`, `closed_iff_disjoint` | Equivalencias mediante la igualdad con el complemento y mediante las bolas disjuntas. |
| Teorema 15.3.7 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `closed_empty`, `closed_all`, `closed_interOf`, `closed_union`, `closed_finiteUnion`<br>[Families](../TratadoAnalisis/Chapter15/Families.lean) · `indexed_closed` | Intersecciones arbitrarias y uniones finitas con sus casos vacíos. |
| Proposición 15.3.8 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `below`, `above`, `open_below`, `open_above` | Las dos semirrectas estrictas son abiertas. |
| Corolario 15.3.9 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `closed_segment`, `closed_single`, `closed_empty`, `closed_all`<br>[Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `not_open_single`, `open_empty`, `open_all` | Cerradura de intervalos y singletons. La recta y el vacío son abiertos y cerrados. |
| Proposición 15.3.10 | [Intervals](../TratadoAnalisis/Chapter15/Intervals.lean) · `not_open_left`, `not_closed_left` | El intervalo cerrado a izquierda y abierto a derecha con extremos distintos falla ambos criterios. |
| Proposición 15.3.11 | [Closed](../TratadoAnalisis/Chapter15/Closed.lean) · `all_balls`, `union_outside`, `finiteness_needed` | Todas las bolas del mismo centro se intersecan en el singleton. Sus complementos dan la unión de cerrados que falla. |

## §15.4 · Puntos adherentes y clausura

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 15.4.1 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `Adherent`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `adherent_iff_inter` | Cada bola corta al conjunto, y el testigo puede ser el centro. |
| Definición 15.4.2 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `closure`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `topology_operators` | La clausura reúne los puntos adherentes y define una operación total. |
| Proposición 15.4.3 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `closure_iff`, `closure_compl_exterior`, `compl_closure` | Adherencia y exterioridad son complementarias en los dos sentidos. |
| Proposición 15.4.4 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `sub_closure`, `closure_mono` | Extensividad y monotonía. |
| Teorema 15.4.5 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `closed_closure` | La apertura del exterior prueba la cerradura de la clausura. |
| Teorema 15.4.6 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `least_closed`, `closed_hull` | La familia de cerrados que contienen al conjunto es no vacía y su intersección es la clausura. |
| Corolario 15.4.7 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `closed_iff` | Los cerrados son los puntos fijos de la clausura. |
| Proposición 15.4.8 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `closure_twice` | La clausura es idempotente. |
| Proposición 15.4.9 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `closure_empty`, `closure_all`, `closure_single` | El vacío, la recta y cada singleton se conservan. |
| Teorema 15.4.10 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `closure_union`, `closure_inter`, `closure_unionOf`, `closure_interOf` | Igualdad para la unión binaria e inclusiones para intersecciones y familias arbitrarias. |
| Proposición 15.4.11 | [Closure](../TratadoAnalisis/Chapter15/Closure.lean) · `strict_closure_inter`, `strict_closure_unionOf`<br>[Operations](../TratadoAnalisis/Chapter15/Operations.lean) · `closure_punctured` | Dos semirrectas disjuntas comparten un punto adherente. La unión de los complementos de bolas concéntricas omite sólo el centro. |

## §15.5 · Puntos de acumulación y puntos aislados

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 15.5.1 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `acc_iff`, `acc_distance`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `acc_iff_inter` | Tres fórmulas equivalentes con testigo distinto, distancia positiva o bola privada del centro. |
| Definición 15.5.2 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `derived`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `topology_operators` | El derivado se obtiene probando la adherencia al conjunto sin el punto examinado. |
| Proposición 15.5.3 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `derived_sub`, `derived_mono` | La acumulación implica adherencia y respeta inclusiones. |
| Teorema 15.5.4 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `closure_decomposition`, `closed_iff_derived` | La clausura es la unión con el derivado. Un conjunto es cerrado si y sólo si contiene su derivado. |
| Definición 15.5.5 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `Isolated` | Se exige pertenencia y una bola que sólo corta al conjunto en el centro. |
| Proposición 15.5.6 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `isolated_iff`, `isolated_set` | El conjunto de aislados es la diferencia entre el conjunto y su derivado. |
| Teorema 15.5.7 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `closed_derived` | En torno a un punto que no es de acumulación se construye una vecindad disjunta del derivado. |
| Teorema 15.5.8 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `derived_union`, `derived_unionOf` | El derivado conserva uniones binarias. Para uniones arbitrarias se prueba la inclusión. |
| Proposición 15.5.9 | [Accumulation](../TratadoAnalisis/Chapter15/Accumulation.lean) · `derived_empty`, `derived_single`<br>[Intervals](../TratadoAnalisis/Chapter15/Intervals.lean) · `derived_segment`, `strict_derived_unionOf` | El derivado del intervalo abierto es el intervalo cerrado. Los singletons indexados por ese intervalo dan la inclusión estricta. |

## §15.6 · Frontera de un conjunto

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 15.6.1 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `frontier_iff`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `frontier_iff_inter` | Toda bola corta simultáneamente al conjunto y a su complemento. |
| Definición 15.6.2 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `frontier`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `topology_operators` | La operación de frontera está definida sobre todas las partes. |
| Teorema 15.6.3 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `frontier_closures`, `frontier_iff` | La definición por dos clausuras equivale a la condición de bolas del manuscrito. |
| Teorema 15.6.4 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `frontier_diff`, `closure_parts`, `partition_line` | La frontera es la clausura sin el interior. Se obtiene la partición de la recta y las tres disjunciones. |
| Proposición 15.6.5 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `closed_frontier`, `frontier_complement` | La frontera es cerrada e invariante por complementación. |
| Teorema 15.6.6 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `open_iff_frontier`, `closed_iff_frontier` | Los abiertos evitan su frontera y los cerrados la contienen. Se prueban ambas recíprocas. |
| Corolario 15.6.7 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `frontier_empty_iff` | Tener frontera vacía equivale a ser abierto y cerrado. |
| Proposición 15.6.8 | [Frontier](../TratadoAnalisis/Chapter15/Frontier.lean) · `frontier_empty`, `frontier_all`, `frontier_single`, `frontier_not_mono`<br>[Intervals](../TratadoAnalisis/Chapter15/Intervals.lean) · `frontier_segment`, `frontier_closed_segment` | Los dos extremos forman la frontera del intervalo. La inclusión de un singleton en la recta refuta la monotonía. |

## §15.7 · Operaciones de interior, clausura y frontera

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Proposición 15.7.1 | [Interior](../TratadoAnalisis/Chapter15/Interior.lean) · `interior_mono`<br>[Operations](../TratadoAnalisis/Chapter15/Operations.lean) · `interior_empty`, `interior_all`, `interior_twice`, `interior_inter`, `interior_finite`, `interior_union`, `interior_unionOf`, `interior_interOf` | Normalizaciones, idempotencia, intersecciones finitas e inclusiones indexadas. |
| Proposición 15.7.2 | [Adjacent](../TratadoAnalisis/Chapter15/Adjacent.lean) · `strict_interior_union`<br>[Operations](../TratadoAnalisis/Chapter15/Operations.lean) · `strict_interior_interOf` | El punto común de intervalos contiguos y el centro de todas las bolas prueban que las inclusiones pueden ser propias. |
| Teorema 15.7.3 | [Operations](../TratadoAnalisis/Chapter15/Operations.lean) · `frontier_union`, `frontier_inter` | La frontera de la unión y la de la intersección se contienen en la unión de las fronteras. |
| Proposición 15.7.4 | [Adjacent](../TratadoAnalisis/Chapter15/Adjacent.lean) · `adjacent_union`, `adjacent_inter`, `strict_frontier_pair`, `strict_examples` | El mismo par de intervalos cerrados contiguos hace estrictas las dos inclusiones. |
| Corolario 15.7.5 | [Operations](../TratadoAnalisis/Chapter15/Operations.lean) · `frontier_difference` | La diferencia es una intersección con un complemento. |
| Proposición 15.7.6 | [Operations](../TratadoAnalisis/Chapter15/Operations.lean) · `frontier_interior`, `frontier_closure`, `strict_frontier_interior`, `strict_frontier_closure` | Tomar antes interior o clausura puede reducir la frontera. Un singleton y su complemento son los testigos. |

## §15.8 · Descripciones secuenciales y el alcance de la elección

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Lema 15.8.1 | [Scale](../TratadoAnalisis/Chapter15/Scale.lean) · `eta`, `cofinal_radii` | Los recíprocos de los numerales sucesores son positivos y acaban por ser menores que cualquier radio positivo. |
| Teorema 15.8.2 | [Scale](../TratadoAnalisis/Chapter15/Scale.lean) · `closure_scale`, `derived_scale`, `frontier_scale`, `interior_scale`, `exterior_scale` | Los cinco criterios se prueban con la misma escala numerable. |
| Definición 15.8.3 | [Sequential](../TratadoAnalisis/Chapter15/Sequential.lean) · `seqClosure`, `seq_graph`<br>[SequenceGraphs](../TratadoAnalisis/Chapter15/SequenceGraphs.lean) · `seq_image`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `encoded_seq` | El límite de una sucesión con recorrido contenido en el conjunto se expresa también sobre triples de ω. |
| Proposición 15.8.4 | [Sequential](../TratadoAnalisis/Chapter15/Sequential.lean) · `sub_seq`, `seq_sub`, `seq_mono`, `seq_empty`, `seq_all`, `seq_union`, `visits_seq` | Inclusiones, monotonía y casos extremos. La ley binaria se prueba extrayendo una subsucesión que visita uno de los dos lados. |
| Proposición 15.8.5 | [Sequential](../TratadoAnalisis/Chapter15/Sequential.lean) · `seq_acc`, `BothSides`, `seq_frontier` | Las sucesiones suficientes para acumulación y frontera dan testigos en cada bola. |
| Teorema 15.8.6 | [Enumerated](../TratadoAnalisis/Chapter15/Enumerated.lean) · `Enumerates`, `approximate_spec`, `approximate_limit`, `enumerated_closure`, `enumerated_acc`<br>[SequenceGraphs](../TratadoAnalisis/Chapter15/SequenceGraphs.lean) · `enumeration_graph` | La sobreyección dada permite tomar el primer índice válido, también al excluir el posible límite. |
| Proposición 15.8.7 | [RationalLine](../TratadoAnalisis/Chapter15/RationalLine.lean) · `rational_approximants`, `seq_open_closure` | En un abierto se obtienen aproximantes racionales de índice mínimo y la igualdad de las dos clausuras. |
| Teorema 15.8.8 | [Sequential](../TratadoAnalisis/Chapter15/Sequential.lean) · `closed_seq`, `open_seq`, `seq_closed_empty`, `seq_open_all`<br>[Enumerated](../TratadoAnalisis/Chapter15/Enumerated.lean) · `enumerated_closed`, `enumerated_open` | Las implicaciones directas valen en general. Las inversas usan enumeraciones del conjunto para cerradura y del complemento para apertura. |
| Teorema 15.8.9 | [Conditional](../TratadoAnalisis/Chapter15/Conditional.lean) · `CountableChoice`, `under_countable_choice`<br>[SequenceGraphs](../TratadoAnalisis/Chapter15/SequenceGraphs.lean) · `GraphChoice`, `countable_choice_iff` | La elección numerable de reales se declara como hipótesis para las seis conclusiones generales. |
| Lema 15.8.10 | [Uncountable](../TratadoAnalisis/Chapter15/Uncountable.lean) · `thirds`, `avoid_spec`, `nested_step`, `missing_real`, `no_surjection`, `no_two_enumerations` | Tercios cerrados encajados evitan todos los términos. Entretejer dos listas del conjunto y su complemento daría una sobreyección imposible. |
| Teorema 15.8.11 | [Enumerated](../TratadoAnalisis/Chapter15/Enumerated.lean) · `seq_dense_side`, `dense_sides`<br>[Irrationals](../TratadoAnalisis/Chapter15/Irrationals.lean) · `rational_sides` | Bastan partes enumeradas densas en cada lado. La copia racional y su traslación realizan las hipótesis. |

## §15.9 · Densidad e intervalos

| Entrada | Módulos y declaraciones | Correspondencia |
|---|---|---|
| Definición 15.9.1 | [Density](../TratadoAnalisis/Chapter15/Density.lean) · `DenseSet`, `dense_points` | Densidad significa que cada punto de la recta es adherente. |
| Teorema 15.9.2 | [Density](../TratadoAnalisis/Chapter15/Density.lean) · `dense_opens`, `dense_intervals` | Dos equivalencias con los abiertos no vacíos y los intervalos abiertos de extremos ordenados. |
| Proposición 15.9.3 | [RationalLine](../TratadoAnalisis/Chapter15/RationalLine.lean) · `rationalLine`, `rational_image`, `dense_rationals`, `rational_in_open` | La copia es la imagen de la incrustación de §12 y corta a todo abierto no vacío. |
| Proposición 15.9.4 | [Density](../TratadoAnalisis/Chapter15/Density.lean) · `dense_complement`, `dense_frontier`, `dense_pair` | El interior del complemento caracteriza la densidad. Si ambos lados son densos, tienen frontera total e interior vacío. |
| Proposición 15.9.5 | [Density](../TratadoAnalisis/Chapter15/Density.lean) · `dense_open_inter`, `dense_meets` | Intersecar un abierto con un denso conserva la clausura y, para el abierto no vacío, produce un punto. |
| Definición 15.9.6 | [RationalLine](../TratadoAnalisis/Chapter15/RationalLine.lean) · `RationalInterval`, `rationalBasis`, `basis_mem`, `basis_open` | La familia se separa en el conjunto potencia y sus intervalos son abiertos no vacíos. |
| Teorema 15.9.7 | [RationalLine](../TratadoAnalisis/Chapter15/RationalLine.lean) · `rational_neighborhood`, `open_rational_union`<br>[RealTopology](../TratadoAnalisis/Chapter15/RealTopology.lean) · `rational_union_graph` | Un abierto es la unión de todos los intervalos de la familia que contiene. También se verifica la igualdad conjuntista. |
| Proposición 15.9.8 | [Intervals](../TratadoAnalisis/Chapter15/Intervals.lean) · `segment_sandwich`, `left_interval`, `right_interval` | El interior, la clausura y la frontera son iguales para las dos convenciones de intervalo semiabierto. |
| Proposición 15.9.9 | [Irrationals](../TratadoAnalisis/Chapter15/Irrationals.lean) · `exists_irrational`, `translate_irrational`, `dense_translate`, `dense_irrationals`, `disjoint_dense` | Dos partes disjuntas y densas con interiores vacíos y fronteras iguales a la recta. |

## Verificación

La [auditoría del capítulo](../tests/Chapter15Audit.lean) contiene 37 ejemplos y comprueba las dependencias de las pruebas. Incluye los casos de índice vacío, radio estricto, intervalo degenerado y las dos instancias de `rational_sides` sobre las completaciones de Dedekind y Cauchy. En el espacio de nombres de Cauchy, las pruebas generales sólo utilizan el módulo de enumeración racional de §10.2.

El inventario consta de **305 declaraciones públicas** (251 teoremas, 53 definiciones y una abreviatura). El barrido de los 21 módulos abarca 333 declaraciones al incluir las privadas y las generadas por Lean. Sólo se admiten `propext` y `Quot.sound`. El [verificador acumulativo](../scripts/check_release_v020.py) controla además las 1.230 huellas históricas de v0.2.0 por separado.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter15Audit.lean
python3 scripts/check_release_v020.py
```
