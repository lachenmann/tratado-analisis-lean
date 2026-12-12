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

## Resto del capítulo

| Tramo | Evidencia y límite |
|---|---|
| §§0.0 y 0.8–10 | Propósito, resumen de notación, cierre deductivo y transición. No se registran como teoremas adicionales. |
| §§0.2–3 | [Conjuntos elementales](../TratadoAnalisis/Chapter0/ElementarySets.lean) y su [auditoría](../tests/ElementarySetsAudit.lean). La codificación de triples anidados de §0.3.5 se usa de manera efectiva en `functionTriple`. |
| §0.6 | [Cotejo de las 16 entradas iniciales y la proposición 0.6.3 bis](COTEJO-C00-S06.md). La evaluación sigue siendo relacional y no se afirma que sea ejecutable. |
| §0.7 | [Órdenes sobre conjuntos](../TratadoAnalisis/Chapter0/SetOrders.lean) y su [auditoría](../tests/SetOrdersAudit.lean). La unicidad de un supremo o un ínfimo en §0.7.9 no se confunde con existencia general. |

Los textos de alcance de releases anteriores son históricos. Este cierre
se refiere al cotejo en la rama de desarrollo, sin ampliar el corte
certificado de v0.2.0 ni modificar los capítulos 1–11.
