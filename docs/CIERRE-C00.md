# Cierre del cotejo formal del capítulo 0

Referencia: [edición pública del capítulo 0 del Tratado](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-0-fundamento-logico-y-conjuntista.html).
El cierre se refiere a los enunciados matemáticos y a las convenciones de
representación de esa edición. No es una formalización de la sintaxis
de ZF, un verificador de sus esquemas ni una implementación ejecutable
de las operaciones conjuntistas.

## §0.1. Supuestos y metanivel

Lean es el metanivel en el que se expresan las pruebas. Las variables
conjuntistas recorren `ZFSet`, el cociente extensional de `PSet`
suministrado por Mathlib. Los principios del manuscrito se distinguen de
los axiomas del kernel de Lean. Por ejemplo, un resultado que usa
`ZFSet.ext` puede tener huella `propext` y `Quot.sound`, en vez de
mostrar un axioma del kernel llamado «Extensionalidad de ZF».

| Principio de §0.1 | Infraestructura y uso en el capítulo |
|---|---|
| Extensionalidad | `ZFSet.ext`. Identifica conjuntos por pertenencia y justifica la doble inclusión de §0.2.4. |
| Par | `ZFSet.mem_pair` y `ZFSet.mem_singleton` para conjuntos no ordenados. `ZFSet.pair` es otro objeto: el par ordenado de Kuratowski. |
| Unión | `ZFSet.sUnion` y `ZFSet.mem_sUnion`. La unión binaria usa `ZFSet.mem_union` y la unión indexada de §0.6.16 se obtiene de la unión del rango. |
| Potencia | `ZFSet.powerset` y `ZFSet.mem_powerset`. Acota el producto, el conjunto cociente y el ambiente de los triples funcionales. |
| Separación | `ZFSet.sep` y `ZFSet.mem_sep`; se da siempre un conjunto ambiente. No hay comprensión irrestricta. |
| Reemplazo | El manuscrito lo admite. La imagen de Mathlib `ZFSet.image` requiere `Definable₁`; no se identifica con la formalización sintáctica del esquema de ZF. En los puentes del capítulo se construyen imágenes en codominios dados y conjuntos de clases por separación, sin apelar a un reemplazo arbitrario. |
| Infinito | `ZFSet.omega`, `ZFSet.omega_zero` y `ZFSet.omega_succ` están disponibles. En §0.2.5 se usa `omega` solo como ambiente para separar un predicado imposible. El principio inductivo para naturales corresponde al capítulo 1. |
| Fundación | Mathlib ofrece `ZFSet.mem_wf` y `ZFSet.regularity`. No se invocan para justificar los enunciados cotejados en el capítulo 0. Esto no certifica independencia de la representación de `ZFSet`. |

La lógica ambiente clásica del texto no implica que el código adopte
`Classical.choice`. En §0.5.4 el tercero excluido se recibe como
hipótesis para decir «iguales o disjuntas». La implicación de desigualdad
a disjunción y el teorema de partición no lo requieren. En §0.7.3 la
tricotomía recibe explícitamente los dos casos de igualdad. Se consulta
la [fuente fijada de Mathlib](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/SetTheory/ZFC/Basic.lean),
no una versión posterior de la API.

## §§0.1–3. Convenciones y conjuntos elementales

La edición usa el número 0.1.1 tanto para la convención de metanivel como para el subtítulo «Inventario axiomático». La tabla anterior desglosa los principios del inventario. Aquí se cuenta una vez el identificador de la convención. Para los conjuntos se usan [ElementarySets](../TratadoAnalisis/Chapter0/ElementarySets.lean) y su [auditoría](../tests/ElementarySetsAudit.lean).

| Entrada | Representación o declaración |
|---|---|
| 0.1.1 | El tipo `ZFSet` y las variables de Lean distinguen objeto y metanivel. |
| 0.1.2 | Las hipótesis de lógica clásica y las huellas del kernel se distinguen en el inventario anterior. |
| 0.1.3 | `ZFSet.sep` y `ZFSet.mem_sep` con ambiente explícito. |
| 0.2.1 | Inclusión de `ZFSet` por pertenencia. |
| 0.2.2 | `TA_PRO_00001_subset_refl` |
| 0.2.3 | `TA_PRO_00002_subset_trans` |
| 0.2.4 | `TA_THM_00001_subset_antisymm` |
| 0.2.5 | `empty_exists_unique_from`, `TA_PRO_00003_empty_exists_unique` |
| 0.2.6 | `∅` en `ZFSet`. |
| 0.2.7 | `TA_PRO_00004_empty_subset` |
| 0.2.8 | `ZFSet.mem_insert_iff`, `ZFSet.mem_singleton` |
| 0.2.9 | Unión binaria, `ZFSet.mem_union`. |
| 0.2.10 | Intersección binaria, `ZFSet.mem_inter`. |
| 0.2.11 | Diferencia conjuntista en `binary_membership_laws`. |
| 0.2.12 | `mem_powerset_iff` |
| 0.2.13 | `binary_membership_laws` |
| 0.2.14 | `DisjointSets` |
| 0.3.1 | `ordered_pair_formula` |
| 0.3.2 | `singleton_eq_iff` |
| 0.3.3 | `unordered_pair_eq_iff` |
| 0.3.4 | `ordered_pair_eq_iff` |
| 0.3.5 | `functionTriple` utiliza pares anidados. |
| 0.3.6 | `cartesianProductFoundational`, `mem_cartesianProductFoundational` |
| 0.3.7 | `cartesian_product_exists_unique` |

## §§0.4–5. Correspondencias

Los módulos se nombran con relación a `TratadoAnalisis`.
Los portadores forman parte de los predicados; no se extraen
representantes ni se sustituye una relación por una función de Lean.

| Sección | Declaraciones | Cotejo |
|---|---|---|
| 0.4.1 | `SetRelations.IsRelation`, `Relates`, `relates_mem`; puente `cartesianProductFoundational_eq_prod` | Subconjunto del producto de §0.3 y abreviatura por pertenencia del par. |
| 0.4.2 | `SetRelations.relationDomain`, `relationRange`, `mem_relationDomain_iff`, `mem_relationRange_iff` | Ambas separaciones están acotadas por sus portadores y usan el testigo en el otro portador. |
| 0.4.3 | `SetRelations.relationInverse`, `relates_relationInverse_iff` | Intercambio de coordenadas en el producto inverso. |
| 0.4.4 | `SetRelations.relationCompose`, `relates_relationCompose_iff` | La relación de la derecha actúa primero y el testigo pertenece al portador intermedio. |
| 0.4.5 | `SetRelations.TA_PRO_00007_inverse_and_compose_typed` | Las dos inclusiones se prueban en una forma más general que la del texto, pues los constructores ya se acotan por separación. El caso con relaciones tipadas se comprueba expresamente. |
| 0.4.6 | `SetRelations.RelReflexive`, `RelSymmetric`, `RelAntisymmetric`, `RelTransitive`, `RelTotal` | Los cinco predicados cuantifican sobre el portador. |
| 0.4.7 | `SetRelations.IsEquivalenceRelation`, `isEquivalenceRelation_iff_equivalenceOn` | El tipo de la relación se exige además de reflexividad, simetría y transitividad. El puente admite ambas presentaciones al formar el cociente. |
| 0.5.1 | `BinaryQuotient.classOf`, `QuotientPartition.TA_DEF_00015_mem_classOf_iff` | El constructor separa en la orientación a∼x y la simetría demuestra la fórmula x∼a del manuscrito. |
| 0.5.2 | `QuotientPartition.TA_PRO_00008_classOf_subset_and_self` | Existencia por separación, inclusión y pertenencia del representante. La auditoría reúne las tres cláusulas sobre una equivalencia dada por pares. |
| 0.5.3 | `BinaryQuotient.classOf_eq_iff` | Igualdad de clases si y solo si los representantes están relacionados, con ambos en el portador. |
| 0.5.4 | `QuotientPartition.TA_PRO_00009_classOf_eq_or_inter_empty`, `TA_PRO_00009_classOf_inter_empty_of_ne` | Se distingue la forma disyuntiva clásica del núcleo por clases distintas. |
| 0.5.5 | `QuotientPartition.IsPartition` | Bloques en la potencia, exclusión del bloque vacío, disjunción de bloques distintos y recubrimiento. No exige que el propio portador sea habitado. |
| 0.5.6 | `QuotientPartition.TA_THM_00003_quotientSet_isPartition` | Partición por todas las clases. La auditoría aplica el teorema a una equivalencia presentada como conjunto de pares. |
| 0.5.7 | `BinaryQuotient.quotientSet`, `mem_quotientSet_iff` | La separación en la potencia es la definición; la pertenencia equivale a ser la clase de algún representante local. |
| 0.5.8 | `QuotientPartition.TA_PRO_00010_quotientSet_subset`; puente `quotientSet_exists_unique_by_formula` | Se conservan la inclusión en la potencia y la existencia del conjunto. La fórmula canónica lo determina por extensionalidad. |

Los nombres abreviados de la tabla pertenecen al espacio de nombres del
módulo correspondiente. Los [puentes de §§0.4–5](../TratadoAnalisis/Chapter0/RelationManuscriptBridges.lean)
y su [auditoría](../tests/RelationManuscriptBridgesAudit.lean)
se enlazan con el verificador acumulativo.

## §0.7. Órdenes

Véanse [SetOrders](../TratadoAnalisis/Chapter0/SetOrders.lean) y su [auditoría](../tests/SetOrdersAudit.lean).

| Entrada | Declaraciones |
|---|---|
| 0.7.1 | `IsPreorder`, `IsPartialOrder`, `IsTotalOrder` |
| 0.7.2 | `Strict`, `strictOrderGraph`, `relates_strictOrderGraph_iff` |
| 0.7.3 | `strict_irrefl`, `strict_trans`, `strict_trichotomy` |
| 0.7.4 | `IsUpperBound`, `IsLowerBound`, `IsBoundedAbove`, `IsBoundedBelow` |
| 0.7.5 | `IsMaximum`, `IsMinimum` |
| 0.7.6 | `maximum_unique`, `minimum_unique` |
| 0.7.7 | `IsSupremum`, `IsInfimum` |
| 0.7.8 | `supremum_unique`, `infimum_unique` |
| 0.7.9 | `supremum_exists_unique_of_exists`, `infimum_exists_unique_of_exists`. La notación presupone existencia. |

## Resto del capítulo

| Tramo | Evidencia y límite |
|---|---|
| §§0.0 y 0.8–10 | Propósito, resumen de notación, cierre deductivo y transición. No se registran como teoremas adicionales. |
| §0.6 | [Cotejo de sus 16 entradas](COTEJO-C00-S06.md). La evaluación sigue siendo relacional y no se afirma que sea ejecutable. |

Los textos de alcance de releases anteriores son históricos. Este cierre
se refiere al cotejo en la rama de desarrollo, sin ampliar el corte
certificado de v0.2.0 ni modificar los capítulos 1–11.
