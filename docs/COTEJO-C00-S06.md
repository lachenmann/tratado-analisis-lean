# Cotejo del §0.6 — Funciones

Fuente de cotejo: [edición pública del capítulo 0 del Tratado](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-0-fundamento-logico-y-conjuntista.html), §§0.6.1–16. La numeración es la de esa edición. El cotejo verifica enunciados, tipos y alcance de las hipótesis; no equipara la representación extensional con un algoritmo de evaluación.

En la tabla, los nombres de módulos son relativos a `TratadoAnalisis`. Los indicadores «puente» y «formulación relacional» identifican traducciones entre dos interfaces ya presentes; no designan resultados adicionales del manuscrito.

| Sección | Declaraciones y módulo | Correspondencia verificada |
|---|---|---|
| 0.6.1 | `Foundations.FunctionTriple`: `functionTriple`, `IsFunctionTriple`, `TA_DEF_00018_functionTriple_iff`; `Chapter0.FunctionManuscriptBridges`: `functionTriple_iff_graph_subset_and_unique` | Triple con los dos portadores y el grafo. El puente explicita la inclusión del grafo en el producto y la existencia de un único valor en el codominio para cada entrada. |
| 0.6.2 | `Foundations.FunctionSpace`: `FunctionValue`, `functionValue_iff_graph`, `functionValue_exists_unique` | La evaluación se interpreta como pertenencia de un par al grafo. La totalidad y la unicidad requieren una función del tipo indicado y una entrada del dominio. |
| 0.6.3 | `Foundations.FunctionTriple`: `functionTriple_eq_iff` | Igualdad si y solo si coinciden dominio, codominio y grafo. No se sustituye por igualdad puntual con portadores omitidos. |
| 0.6.3 bis | [`Foundations.UniqueRuleFunction`](../TratadoAnalisis/Foundations/UniqueRuleFunction.lean) · `TA_PRO_00427_unique_rule_function` | `TA-PRO-00427` en el manuscrito canónico. Una regla con un único valor en B por cada entrada de A determina un único triple funcional mediante separación en el producto. |
| 0.6.4 | `Foundations.FunctionComposition`: `identityTriple_isFunction`, `identityTriple_value_iff`, `composeTriple_isFunction`, `composeTriple_value_iff`; puente `composeTriple_eq_relationCompose_triple` | La evaluación de la composición conserva el testigo intermedio en el codominio de la primera función. El puente da la igualdad extensional del grafo con la relación compuesta, no solo un criterio de evaluación. |
| 0.6.5 | `Foundations.FunctionComposition`: `TA_PRO_00012_compose_assoc`, `TA_PRO_00012_compose_identity` | Las tres conclusiones son igualdades de triples con los portadores exigidos. |
| 0.6.6 | `Foundations.FunctionInverse`: `InjectiveTriple`, `BijectiveTriple`; `Foundations.UnaryQuotient`: `SurjectiveTriple` | Inyectividad por igualdad de valores, sobreyectividad sobre todo el codominio y conjunción de ambas. Cada predicado incluye la funcionalidad requerida. |
| 0.6.7 | `Foundations.FunctionInverse`: `TA_THM_00004_bijective_iff_existsUnique_inverse`; puente `inverseTriple_eq_relationInverse_triple` | Existencia y unicidad de la inversa bilateral. El puente identifica su grafo con la relación inversa. |
| 0.6.8 | `Foundations.FunctionInverse`: `inverseTriple`, `inverseTriple_isFunction`, `inverseTriple_isTwoSided` | La construcción recibe una prueba de biyectividad. La relación inversa de §0.4 sigue siendo un objeto distinto del triple funcional. |
| 0.6.9 | `Foundations.FunctionImage`: `functionImage`, `functionPreimage`, `mem_functionImage_iff`, `mem_functionPreimage_iff` | Separación en codominio y dominio, respectivamente. Las definiciones admiten conjuntos de entrada arbitrarios; el caso de subconjuntos del texto es una especialización. |
| 0.6.10 | `Foundations.FunctionImage`: `TA_PRO_00013_preimage_laws` | Unión, intersección y diferencia relativa, con la funcionalidad del triple y las hipótesis de subconjunto del texto. |
| 0.6.11 | `Foundations.FunctionSpace`: `functionSpace`, `TA_PRO_00014_mem_functionSpace_iff` | Los elementos de \(B^A\) son triples funcionales, no grafos desnudos ni funciones tipadas de Lean. |
| 0.6.12 | `Foundations.FunctionSpace`: `TA_PRO_00014_functionSpace_exists_unique` | Existencia por separación en un ambiente conjuntista acotado y unicidad por extensionalidad. |
| 0.6.13 | `Foundations.UnaryQuotient`: `quotientProjection_isFunction`, `quotientProjection_value_iff` | La proyección es una función conjuntista y su valor en una entrada del dominio es la clase correspondiente. |
| 0.6.14 | `Foundations.UnaryQuotient`: `TA_PRO_00015_quotientProjection_surjective` | La codificación conjuntista de cada clase aporta un representante como testigo existencial local. No se elige un representante para cada clase. |
| 0.6.15 | `Foundations.UnaryQuotient`: `TA_THM_00005_unary_quotient`, `quotient_factor_iff_values`; `Foundations.SetRelations`: `isEquivalenceRelation_iff_equivalenceOn` | Descenso único por igualdad literal de triples y equivalencia con la fórmula de evaluación sobre clases. Se verifica también que se puede usar una equivalencia presentada como conjunto de pares. |
| 0.6.16 | `Foundations.IndexedFamily`: `IsIndexedFamily`, `IsIndexedSetFamily`, `indexedUnion`, `indexedInter`, `indexedFamily_empty` | Familias como funciones, unión del rango e intersección por separación en el ambiente. Para índices vacíos, la unión es vacía y la intersección es el ambiente. |

En la edición pública del cotejo inicial había 16 entradas. El manuscrito TA-0003 ya incluía la proposición 0.6.3 bis, que completa las 17 filas de esta tabla. Se mantienen las referencias de 0.6.4 a 0.6.16.

Los [puentes](../TratadoAnalisis/Chapter0/FunctionManuscriptBridges.lean)
reutilizan las representaciones existentes. La
[auditoría](../tests/FunctionManuscriptBridgesAudit.lean) comprueba sus
cuatro declaraciones y el uso de una equivalencia por pares en el
descenso. Incluye un control para distinguir dos triples con el mismo
grafo vacío pero distinto codominio.
