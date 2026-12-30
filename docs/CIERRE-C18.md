# Capítulo 18 · Compacidad y conexidad en la recta

El cotejo abarca las 41 entradas numeradas de la [edición publicada](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-18-compacidad-y-conexidad-en-la-recta.html). Las nueve secciones se encuentran en los archivos `_tratado-cap18-01.md` a `_tratado-cap18-09.md` de la [revisión del manuscrito](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos).

El capítulo contiene 6 definiciones, 3 lemas, 10 proposiciones, 11 teoremas y 11 corolarios.

La [interfaz](../TratadoAnalisis/Chapter18/Compactness.lean) reúne 13 módulos. Sobre un intervalo cerrado no vacío se obtienen dos puntos del dominio cuyas imágenes delimitan exactamente el recorrido. Los dos puntos pueden coincidir.

```lean
import TratadoAnalisis.Chapter18.Compactness

open TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter15 TratadoAnalisis.Chapter16
open TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter18

example {F : OrderedFieldData} (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    {a b : El F} (hab : a ≤ b) {f : RFun (closedSegment a b)} (hf : Cont f) :
    ∃ p q : Point (closedSegment a b),
      f p ≤ f q ∧ imageSet f = closedSegment (f p) (f q) :=
  closed_segment_range em C hab hf
```

## Las hipótesis y los testigos

- La finitud de un conjunto se expresa mediante una biyección tipada desde un ordinal natural. Las listas permiten trabajar con índices repetidos. El lema `finite_subcover_iff` recupera una parte finita del conjunto de índices y demuestra la vuelta. Para un triple dado se lee cada abierto por unicidad de su valor.
- En la prueba por supremo se consideran los extremos hasta los que ya hay una subcubierta finita. Un solo abierto que contiene al supremo permite extenderla. Para separar un punto exterior de un compacto se usan bolas abiertas de radio igual a la mitad de la distancia al punto. La desigualdad estricta en ambas bolas basta para la separación.
- El teorema de Bolzano–Weierstrass de §13.11 y la cerradura dan una subsucesión con límite en el compacto. La implicación inversa usa `CountableChoice F` de §15.8.9 en dos lugares. Uno permite construir una sucesión que escapa de todas las cotas y el otro identifica la clausura secuencial con la clausura. La unicidad del límite ya implica `SeqClosed` sin esa hipótesis.
- Heine–Cantor considera todos los pares admisibles de centro y radio. Tras extraer una subcubierta, el mínimo de los semirradios da el radio uniforme. Si la lista es vacía tampoco hay puntos del dominio. El resultado cubre ese caso, mientras que la existencia de extremos exige un punto.
- La caracterización de los conexos incluye el vacío y los conjuntos de un punto. El valor intermedio se alcanza entre los argumentos dados, cualquiera que sea el orden de sus imágenes. El cambio estricto de signo sitúa el cero en el interior. El último corolario usa la convexidad de la imagen entre los valores extremos y también se formula sobre el triple original.

## Correspondencia

Las declaraciones pertenecen a `TratadoAnalisis.Chapter18`. En cada fila se enlaza el módulo que contiene el resultado y sus auxiliares principales.

### §18.1 · Cubiertas

| Entrada | Declaraciones |
|---|---|
| Definición 18.1.1 | [Finite](../TratadoAnalisis/Chapter18/Finite.lean) · `FiniteSet`, `finite_empty`, `finite_iff_listed` |
| Lema 18.1.2 | [Finite](../TratadoAnalisis/Chapter18/Finite.lean) · `FiniteSet.subset`, `FiniteSet.adjoin`, `FiniteSet.union` |
| Definición 18.1.3 | [Core](../TratadoAnalisis/Chapter18/Core.lean) · `Covers`, `Subcover`<br>[Indexed](../TratadoAnalisis/Chapter18/Indexed.lean) · `finite_subcover_iff`, `indexed_covers` |
| Definición 18.1.4 | [Core](../TratadoAnalisis/Chapter18/Core.lean) · `Compact`<br>[Indexed](../TratadoAnalisis/Chapter18/Indexed.lean) · `Compact.indexed`, `lift_subcover`, `compact_indexed_iff` |
| Proposición 18.1.5 | [Core](../TratadoAnalisis/Chapter18/Core.lean) · `compact_empty`, `compact_singleton` |
| Proposición 18.1.6 | [Core](../TratadoAnalisis/Chapter18/Core.lean) · `compact_union`, `compact_list_union` |
| Corolario 18.1.7 | [Indexed](../TratadoAnalisis/Chapter18/Indexed.lean) · `finite_indices`, `compact_finite` |
| Proposición 18.1.8 | [HeineBorel](../TratadoAnalisis/Chapter18/HeineBorel.lean) · `expanding_graph`, `expanding_no_subcover`, `not_compact_univ` |

### §18.2 · Intervalos cerrados

| Entrada | Declaraciones |
|---|---|
| Teorema 18.2.1 | [ClosedInterval](../TratadoAnalisis/Chapter18/ClosedInterval.lean) · `exists_sup`, `approach_sup`, `compact_interval` |
| Proposición 18.2.2 | [ClosedInterval](../TratadoAnalisis/Chapter18/ClosedInterval.lean) · `Compact.relativeClosed`, `Compact.inter_closed` |
| Corolario 18.2.3 | [ClosedInterval](../TratadoAnalisis/Chapter18/ClosedInterval.lean) · `compact_closedSegment`, `compact_segment_union` |

### §18.3 · Heine–Borel

| Entrada | Declaraciones |
|---|---|
| Lema 18.3.1 | [Core](../TratadoAnalisis/Chapter18/Core.lean) · `finite_min`<br>[HeineBorel](../TratadoAnalisis/Chapter18/HeineBorel.lean) · `no_common_radius` |
| Proposición 18.3.2 | [HeineBorel](../TratadoAnalisis/Chapter18/HeineBorel.lean) · `expanding_bound`, `Compact.natural_subcover`, `Compact.bounded` |
| Proposición 18.3.3 | [HeineBorel](../TratadoAnalisis/Chapter18/HeineBorel.lean) · `Compact.closed` |
| Teorema 18.3.4 | [HeineBorel](../TratadoAnalisis/Chapter18/HeineBorel.lean) · `heine_borel`, `open_segment_example`, `compact_pair` |

### §18.4 · Compacidad secuencial

| Entrada | Declaraciones |
|---|---|
| Definición 18.4.1 | [Sequential](../TratadoAnalisis/Chapter18/Sequential.lean) · `SeqCompact`, `seqCompact_graph`, `seqCompact_empty` |
| Teorema 18.4.2 | [Sequential](../TratadoAnalisis/Chapter18/Sequential.lean) · `Compact.sequential` |
| Proposición 18.4.3 | [Sequential](../TratadoAnalisis/Chapter18/Sequential.lean) · `outside`, `outside_family`, `SeqCompact.bounded` |
| Proposición 18.4.4 | [Sequential](../TratadoAnalisis/Chapter18/Sequential.lean) · `SeqCompact.seqClosed`, `SeqCompact.closed` |
| Teorema 18.4.5 | [Sequential](../TratadoAnalisis/Chapter18/Sequential.lean) · `sequential_heine_borel` |

### §18.5 · Imágenes y extremos

| Entrada | Declaraciones |
|---|---|
| Teorema 18.5.1 | [CompactImage](../TratadoAnalisis/Chapter18/CompactImage.lean) · `imageSet_graph`, `open_lift`, `compact_image`, `compact_image_restrict` |
| Corolario 18.5.2 | [CompactImage](../TratadoAnalisis/Chapter18/CompactImage.lean) · `image_closed_bounded`, `bounded_on_compact` |
| Lema 18.5.3 | [Extrema](../TratadoAnalisis/Chapter18/Extrema.lean) · `exists_inf`, `closed_sup_mem`, `closed_inf_mem`, `compact_extrema` |
| Teorema 18.5.4 | [Extrema](../TratadoAnalisis/Chapter18/Extrema.lean) · `weierstrass`, `weierstrass_restrict`, `weierstrass_segment`, `empty_extrema` |
| Corolario 18.5.5 | [Extrema](../TratadoAnalisis/Chapter18/Extrema.lean) · `compact_separation`, `compact_positive`, `nonzero_full`, `reciprocal_bound`, `compact_quotients` |

### §18.6 · Heine–Cantor

| Entrada | Declaraciones |
|---|---|
| Teorema 18.6.1 | [HeineCantor](../TratadoAnalisis/Chapter18/HeineCantor.lean) · `ControlPair`, `controlBall`, `control_cover`, `control_pair`, `heine_cantor`, `heine_cantor_restrict` |
| Corolario 18.6.2 | [HeineCantor](../TratadoAnalisis/Chapter18/HeineCantor.lean) · `uniform_closed_bounded`, `uniform_closedSegment`, `uniform_closed_restrict`, `bounded_alone`, `closed_alone` |
| Corolario 18.6.3 | [HeineCantor](../TratadoAnalisis/Chapter18/HeineCantor.lean) · `subset_nonzero`, `uniform_compact_quotients` |

### §18.7 · Conexidad

| Entrada | Declaraciones |
|---|---|
| Definición 18.7.1 | [Connected](../TratadoAnalisis/Chapter18/Connected.lean) · `Separation`, `Connected`, `separation_iff`, `connected_empty`, `connected_singleton` |
| Proposición 18.7.2 | [Connected](../TratadoAnalisis/Chapter18/Connected.lean) · `Separation.complement`, `connected_iff_clopen` |
| Definición 18.7.3 | [Connected](../TratadoAnalisis/Chapter18/Connected.lean) · `Interval`, `interval_iff_strict`, `interval_closedSegment`, `interval_rays` |
| Teorema 18.7.4 | [Connected](../TratadoAnalisis/Chapter18/Connected.lean) · `interval_connected` |
| Teorema 18.7.5 | [Connected](../TratadoAnalisis/Chapter18/Connected.lean) · `gap_separation`, `connected_interval` |
| Corolario 18.7.6 | [Connected](../TratadoAnalisis/Chapter18/Connected.lean) · `connected_iff_interval`, `disconnected_pair`, `disconnected_punctured` |
| Proposición 18.7.7 | [Connected](../TratadoAnalisis/Chapter18/Connected.lean) · `connected_union`, `interval_union` |

### §18.8 · Imágenes de conexos

| Entrada | Declaraciones |
|---|---|
| Teorema 18.8.1 | [ConnectedImage](../TratadoAnalisis/Chapter18/ConnectedImage.lean) · `relative_preimage`, `Separation.preimage`, `connected_image`, `connected_restrict_image` |
| Corolario 18.8.2 | [ConnectedImage](../TratadoAnalisis/Chapter18/ConnectedImage.lean) · `interval_image`, `interval_restrict_image`, `square_preimage`, `disconnected_preimage` |

### §18.9 · Valor intermedio y recorrido

| Entrada | Declaraciones |
|---|---|
| Teorema 18.9.1 | [Intermediate](../TratadoAnalisis/Chapter18/Intermediate.lean) · `BetweenValues`, `interval_between`, `intermediate_value` |
| Corolario 18.9.2 | [Intermediate](../TratadoAnalisis/Chapter18/Intermediate.lean) · `intermediate_closed` |
| Corolario 18.9.3 | [Intermediate](../TratadoAnalisis/Chapter18/Intermediate.lean) · `StrictBetween`, `intermediate_strict`, `zero_of_sign_change` |
| Corolario 18.9.4 | [Compactness](../TratadoAnalisis/Chapter18/Compactness.lean) · `compact_interval_range`, `closed_segment_range`, `closed_segment_graph`<br>[Intermediate](../TratadoAnalisis/Chapter18/Intermediate.lean) · `two_point_inclusion`, `signJump`, `jump_image`, `jump_discontinuous` |

## Verificación

El [verificador acumulativo](../scripts/check_release_v020.py) exige las 144 declaraciones públicas. La [auditoría](../tests/Chapter18Audit.lean) incluye 26 ejemplos y recorre las constantes de los 13 módulos, incluidas las privadas y las generadas. Admite únicamente `propext` y `Quot.sound`. Examina por separado la elección numerable y las dependencias de los resultados generales. Los ejemplos de aplicación a las completaciones de Dedekind y Cauchy quedan fuera de esa clausura de dependencias.

```sh
lake build
lake env lean -DwarningAsError=true tests/Chapter18Audit.lean
python3 scripts/check_release_v020.py
```
