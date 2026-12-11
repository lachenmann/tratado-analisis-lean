# Cotejo formal del capítulo 5 · Cortaduras de Dedekind

La referencia es la [edición pública del capítulo 5](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-5-cortaduras-de-dedekind.html). La tabla cubre las 15 entradas de §§5.1–5.5 y distingue los enunciados ya formulados en Lean de los puentes que completan el cotejo. Los portadores, las clases racionales y el grafo de la incrustación son los conjuntos `ZFSet` del tratado.

## §§5.1–5.2 · Cortaduras y secciones racionales

| Entrada | Declaraciones Lean | Alcance y diferencias |
|---|---|---|
| 5.1.1 | `IsDedekindCut`, `TA_DEF_00079_isDedekindCut_iff`, `cut_inhabited`, `cut_exterior_inhabited`, `cut_member_lt_nonmember`, `TA_THM_00031_rational_archimedean_graph` | Definición exacta. Exige inclusión en ℚ, desigualdad con ∅ y con ℚ, clausura inferior y un elemento estrictamente mayor dentro de la cortadura para cada miembro. Los dos primeros testigos se extraen con tercero excluido explícito. Cualquier racional exterior es una cota superior estricta. La ausencia de máximo se refiere al propio lado inferior y las existencias locales no requieren elección. La auditoría verifica que ℚ también carece de máximo. En ∅, las cláusulas que parten de un miembro son vacuas. |
| 5.1.2 | `dedekindCutsTA`, `TA_PRO_00079_mem_dedekindCuts_iff` | La Separación se hace dentro de la potencia de ℚ. La pertenencia al conjunto equivale exactamente al predicado de 5.1.1. Esta construcción clásica no proporciona códigos finitos ni un test uniforme de pertenencia a cortaduras arbitrarias. |
| 5.1.3 | `dedekindCutsTA`, `TA_DEF_00080_dedekindCuts_eq_sep` | Igualdad definicional con el conjunto separado de 5.1.2. En este punto se fija el portador. |
| 5.2.1 | `rationalSection`, `TA_DEF_00081_mem_rationalSection_iff`, `rationalSection_self_not_mem`, `compareRatCodes_lt_iff_mem_section` | La sección se separa en ℚ usando el orden estricto y excluye su extremo. El puente de decisión identifica la salida `.lt` del comparador racional con la pertenencia cuando se suministran los dos nombres. |
| 5.2.2 | `rationalSection_isDedekindCut`, `TA_PRO_00080_rationalSection_mem`, `rationalSection_sub_one_mem`, `rationalSection_self_not_mem`, `TA_THM_00034_rational_density`, `rational_ne_rationalSection` | La pertenencia a `dedekindCutsTA` verifica las cuatro condiciones. Se reutilizan el testigo interior q − 1, el testigo exterior q, la transitividad y la densidad racional. El nuevo lema prueba la desigualdad literal entre q y su sección. Una clase racional tiene al menos tres pares representantes distintos, mientras un par de Kuratowski tiene a lo sumo dos elementos. Por tanto, un par representante que pertenece a q no puede pertenecer a la sección, que solo contiene clases racionales. |

## §5.3 · La cortadura α₂

| Entrada | Declaraciones Lean | Alcance y diferencias |
|---|---|---|
| 5.3.1 | `alphaTwoCut`, `TA_DEF_00082_mem_alphaTwoCut_iff`, `mem_alphaTwoCut_iff_square`, `squareFractionCodes`, `squareFractionCodes_value`, `alphaTwoMemCodes`, `alphaTwoMemCodes_spec`, `alphaTwoMemCodes_congr`, `alphaTwoMemCodes_respects_ratRel` | Separación en ℚ de los negativos y los miembros de `sqrtTwoSet`. El puente despliega S₂ mediante el valor de `RatMul q q` y su comparación estricta con `ratTwoTA`. El test reutiliza el comparador racional sobre `FractionCodes`. Da `true` si y solo si la clase pertenece a α₂, y su salida se conserva bajo `ratRel`. No extrae códigos de un `ZFSet`. |
| 5.3.2 | `TA_PRO_00081_alphaTwoCut_mem`, `alphaTwoCut_isDedekindCut`, `alphaTwoCut_zero_mem`, `alphaTwoCut_two_not_mem`, `alphaTwoCut_lower_closed`, `alphaTwoCut_no_maximum` | Verificación exacta del enunciado. Los racionales 0 y 2 dan el testigo interior y exterior. La clausura usa la monotonía del cuadrado sobre los no negativos. Para subir dentro de α₂, la prueba usa densidad para negativos, 1 para cero y una perturbación racional con denominador 2(q + 1) para positivos. |
| 5.3.3 | `TA_PRO_00082_alphaTwoCut_ne_rationalSection`, `TA_THM_00032_no_rational_square_two`, `positive_square_two_separator`, `alphaTwoCut_rationalSection_distinguishing_member` | Para todo racional a, α₂ y su sección difieren. El puente entrega el racional que pertenece a exactamente una de ellas. La prueba distingue a no positivo o positivo, y descarta a² = 2. En el caso a² > 2 construye un racional inferior con cuadrado mayor que 2 mediante una perturbación con denominador 2(a + 1). No intervienen supremos, operaciones de cortaduras ni la existencia de una raíz real. |

## §§5.4–5.5 · Orden e imagen racional

| Entrada | Declaraciones Lean | Alcance y diferencias |
|---|---|---|
| 5.4.1 | `DedLE`, `TA_DEF_00083_dedLE_iff_subset` | El orden es inclusión con ambos argumentos en `dedekindCutsTA`. En subconjuntos racionales arbitrarios, la auditoría exhibe dos singleton incomparables. |
| 5.4.2 | `dedLE_refl`, `dedLE_antisymm`, `dedLE_trans`, `TA_THM_00040_total_order_package`, `TA_THM_00040_dedLE_total`, `subset_failure_witness`, `cut_reverse_subset_of_witness` | Las leyes de orden parcial no usan tercero excluido. Para probar totalidad se usa al separar el caso de inclusión y al extraer un testigo de su fallo. Dado el testigo de diferencia, la inclusión inversa se deduce de la clausura inferior y la tricotomía racional. En ese paso no se usa la ausencia de máximo. La totalidad es proposicional. |
| 5.4.3 | `DedLT`, `TA_COR_00015_dedLT_iff_proper_subset` | El orden estricto equivale a inclusión propia. La formulación de `⊂` exige inclusión en un sentido y niega la inversa. Es equivalente a inclusión y desigualdad por doble inclusión, sin tercero excluido. |
| 5.5.1 | `dedekindEmbeddingGraph`, `TA_DEF_00084_mem_embeddingGraph_iff`, `TA_DEF_00084_embeddingGraph_isFunc`, `dedekindEmbeddingFunction`, `TA_DEF_00084_embeddingFunction_isTriple`, `dedekindEmbedding_value_iff` | El grafo se separa en el producto ℚ × ℝ_D. La sección pertenece al codominio y es el valor único. El puente de evaluación usa `FunctionValue` del triple que lleva ese mismo grafo. |
| 5.5.2 | `TA_PRO_00083_ratLE_iff_sections_subset`, `dedekindEmbedding_le_iff` | La equivalencia entre el orden racional y la inclusión de secciones usa la tricotomía proposicional de ℚ. La formulación por valores del triple no usa la totalidad clásica de las cortaduras. |
| 5.5.3 | `TA_COR_00016_rationalSection_injective`, `TA_COR_00016_ratLT_iff_sections_dedLT`, `dedekindEmbedding_injective`, `dedekindEmbedding_lt_iff` | La inyectividad y la equivalencia de los órdenes estrictos se transportan de las secciones al mismo triple funcional de 5.5.1. |
| 5.5.4 | `TA_COR_00017_alphaTwo_outside_embedding_image`, `dedekindEmbeddingImage`, `mem_dedekindEmbedding_image_iff`, `alphaTwo_outside_dedekindEmbedding_image`, `dedekindEmbedding_not_surjective`, `dedekindEmbedding_image_proper_subset` | La imagen conjuntista se forma con `functionImage` sobre el dominio entero del triple. α₂ pertenece al codominio y queda fuera de la imagen, con lo que se obtiene la inclusión propia y la no sobreyectividad. |

## Alcance

- §5.0 motiva la construcción a partir de la incompletitud racional.
- §5.6 recapitula la construcción del portador, del orden y de la copia racional propia. §5.7 reúne las notas bibliográficas.
- §5.8 anuncia la aritmética de las cortaduras. Este cotejo cubre la construcción y la incrustación de órdenes. Las operaciones sobre cortaduras y la completitud se estudian en capítulos posteriores.

La [auditoría del capítulo](../tests/Chapter05Audit.lean) comprueba ejemplos de uso, decisiones sobre nombres racionales y las dependencias axiomáticas de las declaraciones nuevas.
