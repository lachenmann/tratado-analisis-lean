# Correspondencia en desarrollo

El [índice de la edición](https://matematicaabierta.cl/libros/capitulos/index.html) termina el tomo I en el capítulo 24. La referencia para este tramo es la [revisión c2c2cb5e](https://github.com/lachenmann/matematica-abierta/tree/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/capitulos). Las entradas incluyen definiciones y notación. Un enunciado puede requerir varias declaraciones de Lean y algunos lemas se usan en más de un cotejo.

| Capítulos | Resultados y alcance |
|---|---|
| [19](CIERRE-C19.md) y [20](CIERRE-C20.md) | Aproximación de primer orden, inversas, derivadas laterales, valor medio, Darboux, Taylor y Peano. Se conserva la distinción entre el dominio de la función y el de su derivada. |
| [21](CIERRE-C21.md) y [22](CIERRE-C22.md) | Sumas de Darboux, etiquetas, malla, acumulación, Newton–Leibniz, integración por partes y sustitución. La partición inductiva determina el par conjuntista de longitud y triple de nodos. La función de etiquetas determina una suma única. |
| [23](CIERRE-C23.md) y [24](CIERRE-C24.md) | Convergencia uniforme, intercambio con integrales y derivadas, radios y extremos, series de Taylor y una función suave no analítica. La convergencia interior se formula mediante una distancia estrictamente mayor admitida por la serie. |

El [glosario de la edición](https://github.com/lachenmann/matematica-abierta/blob/c2c2cb5e8521088e44a736ec8e9d61d980f7fdff/libros/otros/tratado-de-analisis-glosario.md) organiza 163 referencias internas a nociones. Se usa como índice terminológico. Las definiciones se cotejan en los capítulos de origen, sin volver a contarlas como teoremas independientes.

El [control de los cotejos](../scripts/check_tomo_i.py) contrasta los identificadores de las tablas con la numeración de la revisión indicada. Hay 1.116 identificadores únicos en los capítulos 0–24. El control detecta entradas ausentes, sobrantes, repetidas y enlaces locales rotos. La correspondencia matemática se explica en cada capítulo y la comprobación de las pruebas corresponde a Lean.

## Capítulos anteriores

La [correspondencia del capítulo 18](CIERRE-C18.md) vincula las 41 entradas sobre compacidad y conexidad con los módulos de `TratadoAnalisis.Chapter18`, desde la biyección que acredita finitud hasta el recorrido de una función continua.

La [correspondencia del capítulo 17](CIERRE-C17.md) vincula las 36 entradas sobre continuidad con los módulos de `TratadoAnalisis.Chapter17` y detalla los dominios y las cotas de las funciones elementales.

La [correspondencia del capítulo 16](CIERRE-C16.md) vincula las 40 entradas sobre límites de funciones con los módulos de `TratadoAnalisis.Chapter16` y precisa los dominios de aproximación.

La [correspondencia del capítulo 15](CIERRE-C15.md) vincula las 79 entradas sobre topología de la recta real con los módulos de `TratadoAnalisis.Chapter15` y detalla las hipótesis de los criterios secuenciales.

La [correspondencia del capítulo 14](CIERRE-C14.md) vincula las 66 entradas sobre series numéricas con los módulos de `TratadoAnalisis.Chapter14`.

La [correspondencia del capítulo 13](CIERRE-C13.md) vincula las 76 entradas sobre sucesiones reales con los módulos de `TratadoAnalisis.Chapter13`.

La [correspondencia del capítulo 12](CIERRE-C12.md) identifica por su número editorial cada una de las 38 entradas y las declaraciones de `TratadoAnalisis.Chapter12` que la formalizan.

| ID | Prueba humana | Declaración Lean | Módulo |
|---|---|---|---|
| TA-THM-00023 (§2.3.1) | TA-PRF-00073 | `TratadoAnalisis.Foundations.BinaryQuotient.TA_THM_00023_binary_quotient` | [`BinaryQuotient.lean`](../TratadoAnalisis/Foundations/BinaryQuotient.lean) |

El cociente es el conjunto de clases de equivalencia construido por
Separación en la potencia de $A$. No se elige un representante por clase.
El lema `binaryQuotientLift_value_iff` da
exactamente la fórmula existencial del grafo, y el teorema afirma la
existencia y unicidad entre todos los triples que cumplen la ecuación
de descenso. La [auditoría](../tests/BinaryQuotientAudit.lean) comprueba
además que se recuperan los grafos existentes de la suma y el producto
de enteros. El resultado no forma parte del corte certificado de `v0.2.0`.

# Correspondencia vigente v0.2.0 — certificada

Véase [C08](TA-LEAN-0011-C08.md) y la [CI #19 de main](https://github.com/lachenmann/tratado-analisis-lean/actions/runs/45512352728), PASS. Se distinguen 27 resultados numerados del capítulo 8, TA-NOT-00019 y TA-PRO-00014. A continuación, correspondencia histórica.

# Correspondencia editorial — TA-LEAN-0010

Los nombres de módulos de esta tabla se sitúan bajo `TratadoAnalisis/Chapter7_0010/`. Las declaraciones de esta tabla comparten el namespace `TratadoAnalisis.Chapter7_0010`. Cada resultado se cotejó con el enunciado editorial; donde la prueba difiere se indica expresamente.

| ID | Prueba humana | Declaraciones Lean | Módulo |
|---|---|---|---|
| TA-PRO-00104 | TA-PRF-00208 | `TA_PRO_00104_upper_iff_subset_0010` | `Consequences0010.lean` |
| TA-DEF-00104 | — | `DedSupUnion0010`; `mem_dedSupUnion_iff_0010`; `TA_DEF_00104_union_eq_0010`; `TA_DEF_00104_union_subset_rationals_0010` | `Consequences0010.lean`, `I03EditorialBridges0010.lean` |
| TA-THM-00056 | TA-PRF-00211 | `TA_THM_00056_dedekind_complete_0010`; `supremum_iff_dedekind_lub_0010` | `Completeness0010.lean`, `SupremumBridge0010.lean` |
| TA-COR-00025 | TA-PRF-00212 | `TA_COR_00025_dedekind_infimum_0010` | `Consequences0010.lean` |
| TA-COR-00026 | TA-PRF-00213 | `TA_COR_00026_dedekind_archimedean_0010` | `Consequences0010.lean` |
| TA-PRO-00106 | TA-PRF-00214 | `IsOrderedCompletionRelational0010`; `TA_PRO_00106_dedekind_completion_0010` | `Completion0010.lean` |
| TA-COR-00027 | TA-PRF-00215 | `TA_COR_00027_rational_section_dense_0010`; `TA_COR_00027_rational_graph_image_dense_0010` | `Completion0010.lean`, `I03EditorialBridges0010.lean` |
| TA-LEM-00028 | TA-PRF-00216 | `TA_LEM_00028_cut_mem_iff_section_lt_0010` | `CutPosition0010.lean` |
| TA-THM-00057 | TA-PRF-00217 | `positive_square_two_exists_unique_0010` (prueba alternativa de Pell) | `N05PositiveSquareUniqueness.lean` |
| TA-COR-00028 | TA-PRF-00218 | `alphaTwo_positive_irrational_square_two_0010`; `positive_square_two_eq_alphaTwo_0010` (prueba alternativa) | `N05PositiveSquareUniqueness.lean` |
| TA-COR-00137 | TA-PRF-00908 | `TA_COR_00137_ded_neg_unique_0010` | `Chapter6Corollaries0010.lean` |
| TA-COR-00138 | TA-PRF-00909 | `TA_COR_00138_rational_division_0010`; `TA_COR_00138_division_exists_unique_0010` | `Chapter6Corollaries0010.lean`, `I03EditorialBridges0010.lean` |

TA-PRO-00105 y TA-THM-00055 ya pertenecían a TA-LEAN-0008; se reutilizan y no se cuentan de nuevo. La tabla cubre el último checkpoint, no todos los nodos de los checkpoints anteriores. Los identificadores editoriales se preservan en las declaraciones correspondientes y no se renumeran al ampliar la formalización.

## Positividad y API estable (v0.1.1)

`TratadoAnalisis.Dedekind.Positivity.TA_DEF_00091_isPositiveCut_iff` identifica `IsPositiveCut α` con `DedLT dedZero α`. La nueva declaración `TratadoAnalisis.Dedekind.isPositiveCut_iff_strictFromLe`, en `Dedekind/SquareRoots.lean`, prueba mediante `Iff.rfl` la equivalencia con `StrictFromLeManual DedLE dedZero α`. Por tanto, esta última es exactamente la condición editorial de positividad de TA-THM-00057 y TA-COR-00028, no una hipótesis adicional.

La interfaz pública emplea `alias` del módulo `Batteries.Tactic.Alias` (dependencia fijada en el manifiesto de Lake). No duplica las demostraciones ni elimina nombres anteriores. Los identificadores editoriales y las 833 huellas históricas se conservan.

| Módulo bajo `TratadoAnalisis/Dedekind/` | Nombre público bajo `TratadoAnalisis.Dedekind` | Nombre histórico bajo `TratadoAnalisis.Chapter7_0010` |
|---|---|---|
| `Completeness.lean` | `complete_ordered_field` | `TA_THM_00056_dedekind_complete_0010` |
| `Completeness.lean` | `supremum_iff_lub` | `supremum_iff_dedekind_lub_0010` |
| `Completeness.lean` | `upper_bound_iff_subset` | `TA_PRO_00104_upper_iff_subset_0010` |
| `Completeness.lean` | `supUnion` | `DedSupUnion0010` |
| `Completeness.lean` | `mem_supUnion_iff` | `mem_dedSupUnion_iff_0010` |
| `Completeness.lean` | `supUnion_eq_sUnion` | `TA_DEF_00104_union_eq_0010` |
| `Completeness.lean` | `supUnion_subset_rationals` | `TA_DEF_00104_union_subset_rationals_0010` |
| `Completeness.lean` | `infimum_exists` | `TA_COR_00025_dedekind_infimum_0010` |
| `Completeness.lean` | `archimedean` | `TA_COR_00026_dedekind_archimedean_0010` |
| `Completeness.lean` | `IsOrderedCompletionRelational` | `IsOrderedCompletionRelational0010` |
| `Completeness.lean` | `ordered_completion` | `TA_PRO_00106_dedekind_completion_0010` |
| `Density.lean` | `rational_section_dense` | `TA_COR_00027_rational_section_dense_0010` |
| `Density.lean` | `rational_graph_image_dense` | `TA_COR_00027_rational_graph_image_dense_0010` |
| `Density.lean` | `cut_mem_iff_section_lt` | `TA_LEM_00028_cut_mem_iff_section_lt_0010` |
| `SquareRoots.lean` | `quadratic_cofinality` | `quadratic_cofinality_proved_0010` |
| `SquareRoots.lean` | `alphaTwo_square_eq_section_two` | `alphaTwo_square_eq_section_two_0010` |
| `SquareRoots.lean` | `alphaTwo_positive_irrational_square_two` | `alphaTwo_positive_irrational_square_two_0010` |
| `SquareRoots.lean` | `positive_cut_mem_iff_square_mem` | `positive_cut_mem_iff_square_mem_0010` |
| `SquareRoots.lean` | `positive_cut_square_injective` | `positive_cut_square_injective_0010` |
| `SquareRoots.lean` | `positive_square_two_eq_alphaTwo` | `positive_square_two_eq_alphaTwo_0010` |
| `SquareRoots.lean` | `positive_square_two_exists_unique` | `positive_square_two_exists_unique_0010` |
| `Arithmetic.lean` | `additive_inverse_unique` | `TA_COR_00137_ded_neg_unique_0010` |
| `Arithmetic.lean` | `rational_division_compatible` | `TA_COR_00138_rational_division_0010` |
| `Arithmetic.lean` | `rational_division_exists_unique` | `TA_COR_00138_division_exists_unique_0010` |

No se introducen deprecaciones antes de v1.0.0. El fichero `certificates/v0.1.1/API_ALIASES.tsv` permite comparar automáticamente las huellas de los aliases con los originales.

## Prerrequisitos matemáticos de v0.1.2

Módulos bajo `TratadoAnalisis`. Los módulos abstractos tienen los namespaces `TratadoAnalisis.AbstractCompleteness.AbsoluteValue`, `TratadoAnalisis.AbstractCompleteness.Equivalences` y `TratadoAnalisis.AbstractCompleteness.NumeralArithmetic`. Los módulos Naturals y Rationals conservan su namespace homónimo. Los nombres públicos son estables y no contienen números de checkpoint.

| ID | Módulo | Declaraciones principales |
|---|---|---|
| TA-THM-00016 | `Naturals.OrderedArithmetic` | `TA_THM_00016_mul_add` |
| TA-THM-00017 | `Naturals.OrderedArithmetic` | `TA_THM_00017_mul_assoc` |
| TA-THM-00018 | `Naturals.OrderedArithmetic` | `TA_THM_00018_mul_comm` |
| TA-THM-00019 | `Naturals.OrderedArithmetic` | `TA_THM_00019_nat_total` |
| TA-THM-00020 | `Naturals.OrderedArithmetic` | `TA_THM_00020_nat_total_order` |
| TA-THM-00021 | `Naturals.OrderedArithmetic` | `TA_THM_00021_strict_iff_mem` |
| TA-THM-00022 | `Naturals.OrderedArithmetic` | `TA_THM_00022_nat_well_order` |
| TA-PRO-00170 | `Naturals.OrderedArithmetic` | `TA_PRO_00170_nat_trichotomy`; `TA_PRO_00170_compare_codes_spec (códigos explícitos)` |
| TA-PRO-00428 | `Naturals.OrderedArithmetic` | `TA_PRO_00428_nat_subset_and_zero_mem_succ` |
| TA-PRO-00077 | `Rationals.Incompleteness` | `TA_PRO_00077_rationals_not_complete` |
| TA-DEF-00071 | `Abstract.AbsoluteValue` | `IsAbsoluteValue`; `TA_DEF_00071_absolute_exists_unique` |
| TA-PRO-00071 | `Abstract.AbsoluteValue` | `absolute_nonnegative`; `absolute_zero_iff`; `absolute_opposite`; `absolute_bounds`; `absolute_mul`; `absolute_le_iff` |
| TA-THM-00035 | `Abstract.AbsoluteValue` | `TA_THM_00035_triangle` |
| TA-DEF-00075 | `Abstract.CompletenessEquivalences` | `HasSeparationProperty`; `HasSeparationPropertyPositive` |
| TA-THM-00038 | `Abstract.CompletenessEquivalences` | `TA_THM_00038_supremum_iff_separation`; `TA_THM_00038_supremum_iff_separation_positive` |
| TA-DEF-00076 | `Abstract.CompletenessEquivalences` | `HasClosedIntervalIntersectionProperty`; `HasClosedIntervalIntersectionPositive` |
| TA-THM-00039 | `Abstract.CompletenessEquivalences` | `TA_THM_00039_complete_iff_intersection`; `TA_THM_00039_supremum_iff_intersection_positive` |
| TA-PRO-00069 | `Abstract.NumeralArithmetic` | `TA_PRO_00069_numeral_arithmetic_order` |

Las leyes naturales y las leyes de suma/producto de numerales usan inducciones sobre códigos Nat locales y transporte a grafos conjuntistas, no la sustitución del portador. En TA-PRO-00170 la parte ejecutable exige códigos explícitos. El tercero excluido se recibe expresamente para buen orden y para los puentes de no vaciedad de las equivalencias de completitud. Las 94 consultas adicionales se fijan en el certificado v0.1.2; véanse [P01](PREREQUISITES-P01.md), [P02](PREREQUISITES-P02.md), [P03](PREREQUISITES-P03.md), [P04](PREREQUISITES-P04.md).

## Desarrollo posterior al corte v0.2.0 — relaciones

| ID | Ítem | Declaraciones Lean |
|---|---|---|
| TA-DEF-00009 | §0.4.1 | `IsRelation`, `Relates` |
| TA-DEF-00010 | §0.4.2 | `relationDomain`, `relationRange` y sus fórmulas de pertenencia |
| TA-DEF-00011 | §0.4.3 | `relationInverse`, `relates_relationInverse_iff` |
| TA-DEF-00012 | §0.4.4 | `relationCompose`, `relates_relationCompose_iff` |
| TA-PRO-00007 | §0.4.5 | `TA_PRO_00007_inverse_and_compose_typed` |
| TA-DEF-00013 | §0.4.6 | `RelReflexive`, `RelSymmetric`, `RelAntisymmetric`, `RelTransitive`, `RelTotal` |
| TA-DEF-00014 | §0.4.7 | `IsEquivalenceRelation`, `isEquivalenceRelation_iff_equivalenceOn` |

El módulo [`Foundations.SetRelations`](../TratadoAnalisis/Foundations/SetRelations.lean)
construye relaciones como conjuntos de pares. La composición retiene el
testigo en el conjunto intermedio y la inversa intercambia los pares.
Se comprueba el acuerdo con la composición y la inversa de triples
funcionales sobre los pares de sus portadores. La
[auditoría](../tests/SetRelationsAudit.lean) coteja, entre otras cosas, una
relación que asigna dos salidas distintas a la misma entrada, el sentido
de la composición y el uso de una equivalencia por pares para formar
clases.

## Desarrollo posterior al corte v0.2.0 — tricotomía de los enteros

| ID | Prueba humana | Módulo | Declaraciones principales |
|---|---|---|---|
| TA-COR-00006 (§2.9.6) | TA-PRF-00090 | [`TratadoAnalisis.Integers.Trichotomy`](../TratadoAnalisis/Integers/Trichotomy.lean) | `compareIntCodes`, `TA_COR_00006_compare_codes_spec`, `compareIntCodes_congr`, `compareIntCodes_respects_intRel`, `TA_COR_00006_int_trichotomy` |

El comparador reutiliza `compareNatCodes` sobre $a+d$ y $c+b$.
Cada salida corresponde a una única alternativa del orden conjuntista.
La salida es la misma cuando se sustituyen ambos pares por representantes
equivalentes. La [auditoría](../tests/IntegerTrichotomyAudit.lean) comprueba
las tres salidas y su correspondencia con el orden estricto entero que usa
el capítulo de racionales. La ejecución requiere pares de códigos como
entrada, no un procedimiento para extraerlos de un `ZFSet`.

## Desarrollo posterior al corte v0.2.0 — tricotomía de los racionales

| ID | Prueba humana | Módulo | Declaraciones principales |
|---|---|---|---|
| TA-PRO-00172 (§3.7.6) | TA-PRF-00349 | [`TratadoAnalisis.Rationals.ExecutableTrichotomy`](../TratadoAnalisis/Rationals/ExecutableTrichotomy.lean) | `compareRatCodes`, `TA_PRO_00172_compare_codes_spec`, `compareRatCodes_congr`, `compareRatCodes_respects_ratRel`, `TA_PRO_00172_rat_trichotomy` |

`compareRatCodes` toma dos fracciones con numerador y denominador
codificados por pares de naturales. El denominador no puede representar
cero. Cuando es negativo, se cambian ambos signos y se verifica que la
clase se conserva. Luego se comparan los productos cruzados con
`compareIntCodes`. Las tres salidas corresponden exactamente al orden
conjuntista, y son invariantes bajo sustitución por fracciones equivalentes.
La [auditoría](../tests/RationalTrichotomyAudit.lean) incluye una sustitución
simultánea por fracciones de distinta escala y con denominadores de signo
opuesto. No se define una extracción ejecutable de códigos de un racional
conjuntista.

## Desarrollo posterior al corte v0.2.0 — clases, particiones y cocientes

| ID | Ítem | Declaraciones Lean |
|---|---|---|
| TA-DEF-00015 | §0.5.1 | `classOf`, `TA_DEF_00015_mem_classOf_iff` |
| TA-PRO-00008 | §0.5.2 | `TA_PRO_00008_classOf_subset_and_self` |
| TA-LEM-00003 | §0.5.3 | `classOf_eq_iff` |
| TA-PRO-00009 | §0.5.4 | `TA_PRO_00009_classOf_eq_of_common_member`, `TA_PRO_00009_classOf_inter_empty_of_ne`, `TA_PRO_00009_classOf_eq_or_inter_empty` |
| TA-DEF-00016 | §0.5.5 | `IsPartition` |
| TA-THM-00003 | §0.5.6 | `TA_THM_00003_quotientSet_isPartition` |
| TA-DEF-00017 | §0.5.7 | `quotientSet`, `mem_quotientSet_iff` |
| TA-PRO-00010 | §0.5.8 | `TA_PRO_00010_quotientSet_subset` |

El módulo [`Foundations.QuotientPartition`](../TratadoAnalisis/Foundations/QuotientPartition.lean)
reutiliza el cociente y el criterio de igualdad de clases de
`Foundations.BinaryQuotient`. El manuscrito escribe `x ∼ a`;
la implementación de la clase usa `a ∼ x`. La simetría identifica ambas.
La formulación disyuntiva de §0.5.4 recibe tercero excluido como
hipótesis explícita; para probar que el cociente es una partición basta
que los bloques distintos sean disjuntos, lo que no requiere esa hipótesis.
La [auditoría](../tests/QuotientPartitionAudit.lean) coteja las condiciones
editoriales de la partición y los casos de portador vacío y de una sola
clase.

## Desarrollo posterior al corte v0.2.0 — composición y descenso unario

| ID | Prueba humana | Módulo | Declaraciones principales |
|---|---|---|---|
| TA-DEF-00019 (§0.6.4) | — | [`Foundations.FunctionComposition`](../TratadoAnalisis/Foundations/FunctionComposition.lean) | `identityTriple`, `composeTriple`, `composeTriple_value_iff`, `composeTriple_graph_iff` |
| TA-PRO-00012 (§0.6.5) | TA-PRF-00018 | `Foundations.FunctionComposition` | `TA_PRO_00012_compose_assoc`, `TA_PRO_00012_compose_identity` |
| TA-DEF-00023 (§0.6.13) | — | [`Foundations.UnaryQuotient`](../TratadoAnalisis/Foundations/UnaryQuotient.lean) | `quotientProjection`, `quotientProjection_isFunction`, `quotientProjection_value_iff` |
| TA-PRO-00015 (§0.6.14) | TA-PRF-00022 | `Foundations.UnaryQuotient` | `TA_PRO_00015_quotientProjection_surjective` |
| TA-THM-00005 (§0.6.15) | TA-PRF-00023 | `Foundations.UnaryQuotient` | `unaryQuotientLift_value_iff`, `quotient_factor_iff_values`, `TA_THM_00005_unary_quotient` |

La composición y la proyección son triples conjuntistas. El descenso
unario afirma la existencia y unicidad de un triple cuya composición
con la proyección es exactamente la función original. Se comprueba
también la equivalencia con la ecuación sobre los representantes.
La proyección es sobreyectiva por testigos locales, sin una elección
simultánea de representantes. La [auditoría](../tests/UnaryQuotientAudit.lean)
coteja el enunciado completo y prueba los casos de dominio vacío y función
constante con todos los elementos equivalentes.

## Desarrollo posterior al corte v0.2.0 — familias indexadas

| ID | Módulo | Declaraciones principales |
|---|---|---|
| TA-DEF-00024 (§0.6.16) | [`Foundations.IndexedFamily`](../TratadoAnalisis/Foundations/IndexedFamily.lean) | `IsIndexedFamily`, `IsIndexedSetFamily`, `mem_indexedFamilyRange_graph_iff`, `indexedUnion`, `indexedInter`, `indexedFamily_empty` |

La familia se representa como un triple funcional. Para subconjuntos de
`U`, la unión es la unión del rango del grafo y la intersección se
construye por Separación en `U`. Con índices vacíos, la unión es vacía y
la intersección es `U`. La [auditoría](../tests/IndexedFamilyAudit.lean)
comprueba las fórmulas de pertenencia, la compatibilidad del rango con
`FamilyImage` y que una familia de un solo índice recupera su valor al
tomar la unión o la intersección.

## Desarrollo posterior al corte v0.2.0 — invertibilidad de funciones

| ID | Prueba humana | Módulo | Declaraciones principales |
|---|---|---|---|
| TA-DEF-00020 (§0.6.6) | — | [`Foundations.FunctionInverse`](../TratadoAnalisis/Foundations/FunctionInverse.lean), [`Foundations.UnaryQuotient`](../TratadoAnalisis/Foundations/UnaryQuotient.lean) | `InjectiveTriple`, `SurjectiveTriple`, `BijectiveTriple` |
| TA-THM-00004 (§0.6.7) | TA-PRF-00019 | `Foundations.FunctionInverse` | `TA_THM_00004_bijective_iff_existsUnique_inverse`, `twoSidedInverse_unique` |
| TA-NOT-00005 (§0.6.8) | — | `Foundations.FunctionInverse` | `inverseTriple`, `inverseTriple_graph_iff` |

Una biyección tiene una única inversa que satisface ambas identidades
de composición como igualdades de triples. La inversa se construye
intercambiando los pares de su grafo por Separación, y solo se define
cuando se aporta una prueba de biyectividad. La
[auditoría](../tests/FunctionInverseAudit.lean) comprueba las dos
identidades en el enunciado, la caracterización por pares del grafo,
una biyección entre conjuntos unitarios y la imposibilidad de una
inversa para la función del vacío a un conjunto unitario.

## Desarrollo posterior al corte v0.2.0 — imagen y preimagen

| ID | Prueba humana | Módulo | Declaraciones principales |
|---|---|---|---|
| TA-DEF-00021 (§0.6.9) | — | [`Foundations.FunctionImage`](../TratadoAnalisis/Foundations/FunctionImage.lean) | `functionImage`, `functionPreimage`, `mem_functionImage_iff`, `mem_functionPreimage_iff` |
| TA-PRO-00013 (§0.6.10) | TA-PRF-00020 | `Foundations.FunctionImage` | `functionPreimage_union`, `functionPreimage_inter`, `functionPreimage_complement`, `TA_PRO_00013_preimage_laws` |

La imagen se separa en el codominio y la preimagen, en el dominio.
Ambas se leen en el grafo del triple, sin extraer una función tipada ni
usar una inversa. Para la intersección se usa la unicidad del valor; para
el complemento, además, su existencia en el codominio. La
[auditoría](../tests/FunctionImageAudit.lean) coteja las tres leyes literales,
la compatibilidad de la imagen con `FamilyImage` y una preimagen para una
función no inyectiva.

## Desarrollo posterior al corte v0.2.0 — conjuntos elementales

El módulo [`Chapter0.ElementarySets`](../TratadoAnalisis/Chapter0/ElementarySets.lean)
coteja §§0.2–3 sobre `ZFSet`. Los controles originales sobre `Set α` se
conservan sin cambios.

- TA-PRO-00001, TA-PRO-00002 y TA-THM-00001: reflexividad y transitividad
  de la inclusión y extensionalidad por doble inclusión.
- TA-PRO-00003 y TA-PRO-00004: existencia y unicidad del vacío por
  separación en un ambiente, y su inclusión en todo conjunto.
- §§0.2.9–14: fórmulas de pertenencia y disjunción.
- §§0.3.1–7: singletons, par no ordenado, representación de Kuratowski,
  igualdad del par ordenado y existencia y unicidad del producto por su
  fórmula de pertenencia. Se reutiliza el producto de `ZFSet`, definido
  por separación en el doble conjunto potencia de la unión. La convención
  para triples se usa en `Foundations.FunctionTriple`.

La [auditoría](../tests/ElementarySetsAudit.lean) cubre las catorce
declaraciones nuevas. Estos puentes no formalizan los axiomas de ZF desde
cero ni alteran los certificados históricos.

## Desarrollo posterior al corte v0.2.0 — órdenes conjuntistas

[`Chapter0.SetOrders`](../TratadoAnalisis/Chapter0/SetOrders.lean)
coteja §0.7 sobre conjuntos de pares de `Foundations.SetRelations`.
Incluye el orden estricto como grafo, irreflexividad, transitividad y
tricotomía con el caso de igualdad explícito. Los máximos y mínimos
exigen pertenencia al subconjunto y las cotas pertenencia al portador.
Supremo e ínfimo se prueban únicos si existen, sin postular existencia.
La [auditoría](../tests/SetOrdersAudit.lean) no importa los cuerpos
ordenados ni la construcción de Dedekind.

## Cotejo del §0.6 — funciones

La [tabla del §0.6](COTEJO-C00-S06.md) vincula las 16 entradas de la
edición pública con sus declaraciones de Lean. Registra los puentes de
inclusión del grafo, composición e inversión como igualdades de
triples conjuntistas.

## Cierre del cotejo del capítulo 0

El [cierre del capítulo 0](CIERRE-C00.md) separa el inventario de
supuestos de §0.1 de los resultados del capítulo y coteja las quince
entradas de §§0.4–5. Los puentes verifican la igualdad del producto
cartesiano usado en ambas interfaces y la existencia y unicidad del
cociente por su fórmula canónica.
