# Cotejo formal del capítulo 5 · Cortaduras de Dedekind

Las 15 entradas de §§5.1–5.5 de `TA-0008` se presentan en el orden de la [edición pública](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-5-cortaduras-de-dedekind.html). Cada fila recoge las declaraciones de Lean por su nombre corto. Las pruebas se refieren a los conjuntos `ZFSet` del tratado. Un racional es una clase de pares de enteros. Una cortadura es un conjunto de racionales.

## §§5.1–5.2 · Cortaduras y secciones racionales

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 5.1.1 | `IsDedekindCut`, `TA_DEF_00079_isDedekindCut_iff`, `cut_inhabited`, `cut_exterior_inhabited`, `cut_member_lt_nonmember`, `TA_THM_00031_rational_archimedean_graph` | El predicado fija $\alpha\subseteq\mathbb Q$ y las cuatro condiciones del texto. Los lemas que obtienen un miembro y un racional exterior a partir de las dos desigualdades de conjuntos reciben `em`. Todo racional exterior supera estrictamente a cada miembro. La auditoría usa la arquimedianidad para mostrar que tampoco $\mathbb Q$ tiene máximo. |
| 5.1.2 | `dedekindCutsTA`, `TA_PRO_00079_mem_dedekindCuts_iff` | La separación se efectúa en $\mathcal P(\mathbb Q)$. El criterio de pertenencia reúne exactamente las condiciones de 5.1.1. |
| 5.1.3 | `dedekindCutsTA`, `TA_DEF_00080_dedekindCuts_eq_sep` | El portador $\mathbb R_D$ es el mismo conjunto separado en 5.1.2. La igualdad se verifica por reducción definicional. |
| 5.2.1 | `rationalSection`, `TA_DEF_00081_mem_rationalSection_iff`, `rationalSection_self_not_mem`, `compareRatCodes_lt_iff_mem_section`, `FractionCodes`, `ratClassOfCodes`, `compareRatCodes`, `TA_PRO_00172_compare_codes_spec`, `compareRatCodes_respects_ratRel`, `exists_fractionCodes_of_mem` | La sección de $q$ contiene exactamente los racionales $r$ con $r<q$. El puente de decisión identifica la pertenencia con el resultado `.lt` de la comparación de los dos nombres dados, en el orden $r,q$. |
| 5.2.2 | `rationalSection_isDedekindCut`, `TA_PRO_00080_rationalSection_mem`, `rationalSection_sub_one_mem`, `rationalSection_self_not_mem`, `TA_THM_00034_rational_density`, `rational_ne_rationalSection`, `rational_midpoint_exists`, `normalizeDenominator_class` | El testigo interior es $q-1$ y el exterior es $q$. La transitividad da la clausura inferior. La densidad racional, demostrada mediante el punto medio, da la ausencia de máximo. Un argumento sobre representantes prueba además $q\ne\delta_q$. |

### Por qué un racional difiere de su sección

Las [definiciones](../TratadoAnalisis/Dedekind/Definition.lean) y la [prueba de que la sección es una cortadura](../TratadoAnalisis/Dedekind/RationalSection.lean) usan el orden racional estricto. La irreflexividad da $q\notin\delta_q$. Para demostrar la desigualdad de los dos conjuntos, la [prueba sobre representantes](../TratadoAnalisis/Dedekind/Chapter05RationalSection.lean) toma un par ordenado que pertenece a la clase $q$. Ese par de Kuratowski tiene a lo sumo dos elementos. Toda clase racional contiene al menos tres pares distintos, obtenidos al multiplicar ambas coordenadas por $1$, $2$ y $3$ después de normalizar el signo del denominador. Por tanto, el par elegido no es un racional y no puede pertenecer a $\delta_q$.

## §5.3 · La cortadura cuadrática

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 5.3.1 | `alphaTwoCut`, `TA_DEF_00082_mem_alphaTwoCut_iff`, `mem_alphaTwoCut_iff_square`, `squareFractionCodes`, `squareFractionCodes_value`, `alphaTwoMemCodes`, `alphaTwoMemCodes_spec`, `alphaTwoMemCodes_congr`, `alphaTwoMemCodes_respects_ratRel`, `sqrtTwoSet`, `TA_DEF_00066_mem_sqrtTwoSet_iff` | Se unen los negativos y $S_2$. La condición $q^2<2$ se expresa mediante un valor `qq` con `RatMul q q qq` y `RatLT qq ratTwoTA`. El procedimiento booleano reconoce la pertenencia a $\alpha_2$ y respeta tanto la igualdad de clases como la equivalencia de representantes. |
| 5.3.2 | `TA_PRO_00081_alphaTwoCut_mem`, `alphaTwoCut_isDedekindCut`, `alphaTwoCut_zero_mem`, `alphaTwoCut_two_not_mem`, `alphaTwoCut_lower_closed`, `alphaTwoCut_no_maximum`, `alphaTwoCut_one_mem`, `TA_LEM_00018_square_strict_mono_nonnegative`, `square_lt_two_gives_larger_member_local` | El cero pertenece a $\alpha_2$ y el dos queda fuera. La prueba de clausura distingue los signos y aplica la monotonía del cuadrado en los no negativos. Para obtener un miembro mayor se usa la densidad si $q<0$, el uno si $q=0$ y una perturbación racional si $q>0$. |
| 5.3.3 | `TA_PRO_00082_alphaTwoCut_ne_rationalSection`, `TA_THM_00032_no_rational_square_two`, `positive_square_two_separator`, `alphaTwoCut_rationalSection_distinguishing_member`, `alphaTwoCut_ne_section_of_nonpositive`, `alphaTwoCut_not_mem_of_square_above` | Para cada $a\in\mathbb Q$ se prueba $\alpha_2\ne\delta_a$ y se exhibe la existencia de un racional que pertenece a exactamente uno de los dos conjuntos. El testigo es $0$ si $a\leq0$ y es $a$ si $a>0$ y $a^2<2$. La irracionalidad excluye la igualdad. Si $a>0$ y $a^2>2$, se obtiene $0<b<a$ con $b^2>2$. |

### Dos elecciones del incremento racional

En 5.3.2 el manuscrito toma $h=(2-q^2)/(2(2q+1))$ para $q\geq0$ con $q^2<2$. Cuando $q=0$ resulta $h=1$. En [la prueba de Lean](../TratadoAnalisis/Dedekind/AlphaTwo.lean) el cero se trata por separado. Para $q>0$ el [lema de aumento](../TratadoAnalisis/Rationals/NoSupremumSqrtTwo.lean) emplea $h=(2-q^2)/(2(q+1))$. En ambos casos $q+h$ pertenece a $\alpha_2$ y es mayor que $q$.

En 5.3.3, si $a>0$ y $a^2>2$, el manuscrito resta $h=(a^2-2)/(2(2a+1))$. El [lema de separación](../TratadoAnalisis/Dedekind/AlphaTwoPrep.lean) resta $h=(a^2-2)/(2(a+1))$. Las dos estimaciones dan $a-h\in\delta_a$ y $a-h\notin\alpha_2$. Estos argumentos utilizan desigualdades racionales. No necesitan la propiedad del supremo ni la existencia de una raíz real.

### Alcance de la decisión efectiva

El [comparador racional](../TratadoAnalisis/Rationals/ExecutableTrichotomy.lean) recibe nombres `FractionCodes`. Cada nombre da el numerador y el denominador mediante pares de naturales y acredita que el denominador representa un entero no nulo. La existencia de un nombre para todo racional se demuestra en `Prop`. Esa prueba por sí sola no define un procedimiento para extraer un nombre de una clase arbitraria.

El [test de la cortadura cuadrática](../TratadoAnalisis/Dedekind/Chapter05AlphaTwo.lean) acepta un nombre de $q$ cuando $q<0$ o $q^2<2$. El primer caso ya incorpora a todos los negativos, de modo que en el segundo se puede omitir la comprobación de $0\leq q$. La tricotomía racional permite recuperar la formulación del manuscrito.

La [auditoría de C05](../tests/Chapter05Audit.lean) comprueba la pertenencia de $-2$, $0$ y $7/5$, y la exclusión de $10/7$. El resultado para $7/5$ coincide con el de $(-14)/(-10)$. También comprueba $7/5\in\delta_{10/7}$. La decisión efectiva cubre estos dos tipos de cortaduras a partir de los nombres indicados. Estos procedimientos no deciden la pertenencia para una cortadura arbitraria.

## §§5.4–5.5 · Orden e imagen racional

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 5.4.1 | `DedLE`, `TA_DEF_00083_dedLE_iff_subset` | El predicado incluye la pertenencia de ambos argumentos a $\mathbb R_D$. En ese dominio equivale a la inclusión. La auditoría exhibe dos subconjuntos incomparables de $\mathbb Q$, los conjuntos unitarios de cero y de uno. |
| 5.4.2 | `dedLE_refl`, `dedLE_antisymm`, `dedLE_trans`, `TA_THM_00040_total_order_package`, `TA_THM_00040_dedLE_total`, `subset_failure_witness`, `cut_reverse_subset_of_witness`, `TA_THM_00001_zfset_eq_iff_subset` | Las leyes de orden parcial se demuestran sin `em`. La totalidad lo usa para distinguir si $\alpha\subseteq\beta$ y, cuando falla la inclusión, extraer un elemento de $\alpha\setminus\beta$. Con tal elemento, la tricotomía racional y la clausura inferior bastan para deducir $\beta\subseteq\alpha$. |
| 5.4.3 | `DedLT`, `TA_COR_00015_dedLT_iff_proper_subset` | Para dos cortaduras, `DedLT` expresa inclusión y desigualdad. Lean escribe la inclusión propia `⊂` como inclusión en un sentido y negación de la inversa. La doble inclusión da la equivalencia sin invocar la totalidad ni extraer un elemento de la diferencia. |
| 5.5.1 | `dedekindEmbeddingGraph`, `TA_DEF_00084_mem_embeddingGraph_iff`, `TA_DEF_00084_embeddingGraph_isFunc`, `dedekindEmbeddingFunction`, `TA_DEF_00084_embeddingFunction_isTriple`, `dedekindEmbedding_value_iff`, `functionTriple`, `FunctionValue`, `functionValue_iff_graph` | El grafo se separa en $\mathbb Q\times\mathbb R_D$. La existencia y unicidad del valor se prueban con la sección. Evaluar el triple en $q$ con valor $\alpha$ equivale a $q\in\mathbb Q$ y $\alpha=\delta_q$. |
| 5.5.2 | `TA_PRO_00083_ratLE_iff_sections_subset`, `dedekindEmbedding_le_iff`, `TA_PRO_00172_rational_trichotomy` | La preservación del orden sigue de la transitividad. Si $\delta_p\subseteq\delta_q$, la alternativa $q<p$ llevaría a $q\in\delta_q$. La tricotomía racional permite concluir $p\leq q$ sin la totalidad del orden de las cortaduras. Con nombres de $p$ y $q$, la inclusión equivale a que la comparación devuelva `.lt` o `.eq` por 3.7.6. |
| 5.5.3 | `TA_COR_00016_rationalSection_injective`, `TA_COR_00016_ratLT_iff_sections_dedLT`, `dedekindEmbedding_injective`, `dedekindEmbedding_lt_iff` | La igualdad de secciones implica igualdad de racionales. El mismo triple funcional de 5.5.1 es inyectivo y preserva y refleja el orden estricto. |
| 5.5.4 | `TA_COR_00017_alphaTwo_outside_embedding_image`, `dedekindEmbeddingImage`, `mem_dedekindEmbedding_image_iff`, `alphaTwo_outside_dedekindEmbedding_image`, `dedekindEmbedding_not_surjective`, `dedekindEmbedding_image_proper_subset`, `TA_COR_00017_not_every_cut_is_section`, `functionImage`, `mem_functionImage_iff` | La imagen del dominio completo consta de las secciones $\delta_q$ con $q\in\mathbb Q$. La cortadura $\alpha_2$ pertenece al codominio y queda fuera de la imagen. De aquí se obtienen la falta de sobreyectividad y la inclusión propia. |

### Dependencias y límites del capítulo

El parámetro `em` de la [prueba de totalidad](../TratadoAnalisis/Dedekind/Order.lean) expresa el tercero excluido para proposiciones arbitrarias. La comparabilidad así obtenida no da un algoritmo para decidir la inclusión de dos cortaduras cualesquiera. La [prueba sobre secciones racionales](../TratadoAnalisis/Dedekind/Embedding.lean) puede utilizar directamente la tricotomía del capítulo 3.

Las declaraciones sobre [el triple canónico](../TratadoAnalisis/Dedekind/EmbeddingTriple.lean) y [su imagen](../TratadoAnalisis/Dedekind/Chapter05Embedding.lean) conservan dominio, codominio y grafo. La auditoría del capítulo incluye consultas de dependencias axiomáticas para las 19 declaraciones de los tres módulos `Chapter05`.

La motivación de §5.0 procede de la incompletitud racional. Los §§5.6–5.8 recapitulan la construcción, reúnen las referencias y anuncian la aritmética. La compatibilidad de la incrustación con las operaciones y la completitud del modelo se estudian en los capítulos siguientes.
