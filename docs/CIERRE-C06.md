# Cotejo formal del capítulo 6 · Aritmética de las cortaduras

La referencia es la [edición pública del capítulo 6](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-6-aritmetica-de-las-cortaduras.html). Las 68 entradas se cotejan con las declaraciones del repositorio. En las tablas, ℚ es `rationalsTA`, D es `dedekindCutsTA`, P es `positiveCutsTA` y N es `nonzeroCutsTA`. Las fórmulas de operaciones racionales se leen como relaciones de sus grafos. El símbolo ι designa `dedekindEmbeddingFunction`, el mismo triple conjuntista del [capítulo 5](CIERRE-C05.md). `em` es la hipótesis explícita `∀ p : Prop, p ∨ ¬p`. Cada fórmula de las tablas resume la firma indicada y sus hipótesis.

## §§6.1–6.2 · Suma y cero

| Entrada | Declaraciones Lean | Firma, hipótesis y diferencias |
|---|---|---|
| 6.1.1 | `TA_LEM_00021_member_lt_exterior` | Para α ∈ D, a ∈ α y u ∈ ℚ con u ∉ α, concluye `RatLT a u`. Solo usa la clausura inferior y la tricotomía racional proposicional. |
| 6.1.2 | `dedAdd`, `TA_DEF_00085_mem_dedAdd_iff` | La pertenencia equivale a que r ∈ ℚ y existan a ∈ α, b ∈ β con `RatAdd a b r`. Se separa en ℚ, sin `em`. |
| 6.1.3 | `TA_PRO_00084_dedAdd_mem` | Si α, β ∈ D, su suma pertenece a D. Recibe `em` para extraer los testigos interiores y exteriores. La clausura inferior se reduce a la resta racional y la ausencia de máximo a aumentar un sumando. |
| 6.1.4 | `dedAddGraph`, `mem_dedAddGraph_iff`, `TA_DEF_00086_dedAddGraph_isFunc`, `dedAddFunction`, `TA_DEF_00086_dedAddFunction_isTriple`, `dedAdd_value_iff` | El grafo se separa en (D × D) × D. Su valor en el par (α, β) es `dedAdd α β`, con el portador tipado. La totalidad en D × D usa 6.1.3 con `em`. El bicondicional por `FunctionValue` conserva los tres portadores y no requiere `em`. |
| 6.1.5 | `TA_PRO_00085_rationalSection_add`, `dedekindEmbedding_add_value_iff` | Para p, q ∈ ℚ y `RatAdd p q r`, la sección de r es la suma de las secciones. La prueba de la inclusión recíproca usa densidad para elegir a entre x − q y p cuando x < p + q. El puente identifica la evaluación de ι en r con la del triple de adición en los valores de ι en p y q. |
| 6.2.1 | `dedZero`, `TA_DEF_00087_dedZero_eq`, `dedZero_mem`, `TA_DEF_00081_mem_rationalSection_iff` | El cero es la sección de `ratZero`, formada por los racionales estrictamente negativos, y pertenece a D. |
| 6.2.2 | `TA_PRO_00086_dedZero_neutral` | Para α ∈ D da las dos igualdades de neutralidad. La segunda se deduce por conmutatividad de las sumas de subconjuntos, sin `em`. |
| 6.2.3 | `TA_COR_00018_embedding_zero`, `dedekindEmbedding_zero_value` | La sección de `ratZero` es `dedZero` por definición. El nuevo lema lo enuncia como valor del triple ι. |

## §6.3 · Opuestos, grupo aditivo y sustracción

| Entrada | Declaraciones Lean | Firma, hipótesis y diferencias |
|---|---|---|
| 6.3.1 | `TA_LEM_00022_boundary_approximation`, `translated_natural_multiple_mem` | Dados α ∈ D y h ∈ ℚ estrictamente positivo, existe a ∈ α con un valor `RatAdd a h ah` exterior. La prueba recibe `em`. El uso directo de la arquimedianidad se detalla en §6.10. |
| 6.3.2 | `dedNeg`, `TA_DEF_00088_mem_dedNeg_iff` | r pertenece si r ∈ ℚ y hay s ∈ ℚ exterior a α con un opuesto ns tal que r < ns. La desigualdad estricta forma parte de la separación. |
| 6.3.3 | `TA_PRO_00087_dedNeg_mem` | Para α ∈ D, `dedNeg α ∈ D`. Usa `em` para los testigos interior y exterior de α. La densidad entre r y ns permite subir sin cambiar el testigo s. |
| 6.3.4 | `dedNegGraph`, `mem_dedNegGraph_iff`, `TA_DEF_00089_dedNegGraph_isFunc`, `dedNegFunction`, `TA_DEF_00089_dedNegFunction_isTriple`, `dedNeg_value_iff` | El triple D → D tiene valor `dedNeg α`. La totalidad usa 6.3.3 con `em`. La evaluación con entrada y salida tipadas no usa `em`. |
| 6.3.5 | `TA_PRO_00088_dedAdd_neg` | Para α ∈ D, α + (−α) = 0_D. La inclusión difícil elige por densidad 0 < h < −x y usa el testigo de 6.3.1 con `em`. |
| 6.3.6 | `TA_COR_00019_rationalSection_neg`, `dedekindEmbedding_neg_value_iff` | Para p ∈ ℚ y `RatNeg p np`, el opuesto de la sección de p es la sección de np. La comparación se realiza en ℚ, sin `em` de cortaduras. El puente expresa la misma compatibilidad mediante las evaluaciones de ι y del triple de opuestos. |
| 6.3.7 | `TA_THM_00041_dedAdd_assoc`, `dedAdd_assoc_of_subsets` | Asociatividad para α, β, γ ∈ D. La prueba con testigos de sumas racionales ya vale para subconjuntos de ℚ, sin `em`. |
| 6.3.8 | `TA_THM_00042_dedAdd_comm`, `dedAdd_comm_of_subsets` | Conmutatividad para α, β ∈ D. Se intercambian los testigos y se usa conmutatividad racional, sin `em`. |
| 6.3.9 | `TA_COR_00020_dedAdd_neg_bilateral` | Para α ∈ D, α + (−α) = 0_D y (−α) + α = 0_D. Usa 6.3.5 con `em` y conmutatividad. |
| 6.3.10 | `TA_THM_00043_additive_group_package`, `cutAdd_group` | El paquete histórico de leyes sobre D y su presentación `IsAbelianGroupFoundational … dedZero CutAdd` reciben `em`. `CutAdd` expresa que el resultado es `dedAdd α β`. |
| 6.3.11 | `TA_PRO_00089_dedAdd_cancel_right`, `TA_PRO_00089_dedAdd_cancel_left`, `TA_COR_00137_ded_neg_unique_0010` | Para α, β, γ ∈ D, la igualdad con un sumando común implica α = β. El corolario adicional, α + β = 0_D implica β = −α, se prueba por cancelación y la ley bilateral. Usa `em`. El módulo histórico del corolario se apoya solo en la cadena aritmética de este capítulo. |
| 6.3.12 | `dedSub`, `TA_DEF_00090_dedSub_eq`, `mem_dedSub_iff`, `dedSub_mem`, `dedSubGraph`, `mem_dedSubGraph_iff`, `dedSubGraph_isFunc`, `dedSubFunction`, `dedSubFunction_isTriple`, `dedSub_value_iff` | α − β se define como α + (−β). El dominio es D × D y el codominio D. La clausura y la totalidad reciben `em`. El bicondicional de evaluación tipada no usa `em`. |
| 6.3.13 | `TA_COR_00021_rationalSection_sub`, `dedekindEmbedding_sub_value_iff` | Para p, q ∈ ℚ y `RatSub p q r`, la sección de r es la resta de las secciones. Compone la compatibilidad de suma y opuesto, sin `em`. El puente expresa el resultado con las evaluaciones del mismo ι y del triple de sustracción. |

## §§6.4–6.5 · Producto positivo y signado

| Entrada | Declaraciones Lean | Firma, hipótesis y diferencias |
|---|---|---|
| 6.4.1 | `IsPositiveCut`, `positiveCutsTA`, `TA_DEF_00091_mem_positiveCuts_iff` | Positividad estricta `DedLT dedZero α`. P se obtiene por separación en D. |
| 6.4.2 | `TA_LEM_00023_characterizations` | Para α ∈ D, equivalen positividad estricta, existencia de un racional positivo interior y 0_ℚ ∈ α. `em` interviene al extraer un testigo del fallo de una inclusión. |
| 6.4.3 | `positivePart`, `TA_DEF_00092_mem_positivePart_iff`, `positivePart_ne_empty` | a pertenece exactamente cuando a ∈ α y `RatLT ratZero a`. Separación en α. La parte positiva está habitada si α es positiva, por 6.4.2. El lema nuevo da explícitamente la desigualdad con ∅. |
| 6.4.4 | `dedPositiveMul`, `TA_DEF_00093_mem_positiveMul_iff` | Para r ∈ ℚ, pertenecer significa tener un producto racional estrictamente mayor, con un factor en cada parte positiva. Separación en ℚ. |
| 6.4.5 | `TA_PRO_00090_positiveMul_mem` | Para α, β ∈ P, `dedPositiveMul α β ∈ P`. Usa `em` para testigos positivos y exteriores. Un producto de exteriores sirve de cota. La densidad entre r y el producto que lo domina evita un máximo. |
| 6.4.6 | `positiveMulFunction`, `mem_positiveMulGraph_iff`, `TA_DEF_00094_positiveMulFunction_isTriple`, `positiveMul_value_iff` | El triple P × P → P evalúa a `dedPositiveMul α β`. La totalidad usa `em`. La evaluación con pertenencias explícitas no usa `em`. |
| 6.4.7 | `TA_PRO_00091_rationalSection_positive`, `dedekindEmbedding_value_iff` | Para p ∈ ℚ, `RatLT ratZero p` implica que su sección, el valor de ι en p, está en P. No necesita `em`. |
| 6.4.8 | `TA_PRO_00092_rationalSection_positiveMul` | Para p, q positivos en ℚ y `RatMul p q pq`, la sección de pq es el producto positivo de las secciones. La inclusión recíproca usa densidad para elegir factores dentro de ellas, con casos x ≤ 0 y x > 0. |
| 6.5.1 | `IsNegativeCut`, `negativeCutsTA`, `TA_DEF_00095_mem_negativeCuts_iff` | Negatividad estricta `DedLT α dedZero`. El conjunto correspondiente se separa en D. |
| 6.5.2 | `TA_PRO_00093_zero_sign_trichotomy`, `TA_PRO_00093_zero_signs_exclusive`, `TA_PRO_00093_zero_sign_package` | Para α ∈ D, cero, positivo o negativo, y exclusión mutua. La disyunción es proposicional y recibe `em` para igualdad y comparabilidad. La exclusión no lo usa. |
| 6.5.3 | `TA_LEM_00024_sign_negation_package`, `TA_LEM_00024_dedNeg_zero` | Para α ∈ D, el opuesto intercambia positivo y negativo en ambos sentidos y deja fijo 0_D. Las equivalencias reciben `em`. La igualdad en cero no lo necesita. |
| 6.5.4 | `dedSignedMul`, `TA_DEF_00096_mem_dedSignedMul_iff`, `TA_DEF_00096_of_zero`, `TA_DEF_00096_of_pos_pos`, `TA_DEF_00096_of_neg_neg`, `TA_DEF_00096_of_pos_neg`, `TA_DEF_00096_of_neg_pos` | Un solo conjunto separado en ℚ recoge las cinco ramas. Cero en cualquiera de los factores da 0_D. (+,+) usa el producto positivo. (−,−) lo aplica a ambos opuestos. (+,−) y (−,+) toman el opuesto del producto positivo tras negar el factor negativo. Las ecuaciones con hipótesis de rama no usan `em`. |
| 6.5.5 | `TA_PRO_00094_closure_sign_package`, `signedMul_positive_of_pos_pos`, `signedMul_positive_of_neg_neg`, `signedMul_negative_of_pos_neg`, `signedMul_negative_of_neg_pos` | Para α, β ∈ D, prueba clausura y cinco resultados de signo. Cero es absorbente por la ecuación de rama. Los signos iguales no nulos dan positivo y los mixtos dan negativo. La clausura y los lemas no nulos reciben `em`. |
| 6.5.6 | `dedMul`, `TA_DEF_00097_dedMul_eq`, `dedMulFunction`, `mem_dedMulGraph_iff`, `TA_DEF_00097_dedMulFunction_isTriple`, `dedMul_value_iff` | El triple D × D → D evalúa al candidato signado. Sobre positivos coincide con 6.4.6. La totalidad usa `em`. La evaluación con pertenencias explícitas no usa `em`. |
| 6.5.7 | `TA_PRO_00095_rationalSection_mul` | Para p, q ∈ ℚ y `RatMul p q pq`, la sección de pq es el producto signado de las secciones. La prueba separa ambos casos de cero, (+,+), (−,−), (+,−) y (−,+) mediante tricotomía racional proposicional. |

## §§6.6–6.7 · Unidad, inversos y división

| Entrada | Declaraciones Lean | Firma, hipótesis y diferencias |
|---|---|---|
| 6.6.1 | `dedOne`, `TA_DEF_00098_dedOne_eq`, `dedOne_mem`, `dedekindEmbedding_value_iff` | La unidad es la sección de `ratOne` y pertenece a D. La fórmula de evaluación de ι identifica el mismo valor en el triple. |
| 6.6.2 | `TA_PRO_00096_dedOne_positive`, `TA_PRO_00096_zero_ne_one`, `TA_PRO_00096_one_mem_positiveCuts` | 1_D es estrictamente positivo, distinto de 0_D y miembro de P. Se conserva el orden estricto de 0_ℚ < 1_ℚ, sin `em`. |
| 6.6.3 | `TA_LEM_00025_dedNeg_involutive` | Para α ∈ D, −(−α) = α. Usa `em` mediante la clausura del opuesto, la ley bilateral y la cancelación. |
| 6.6.4 | `TA_PRO_00097_positiveMul_one`, `positive_one_witness` | En ambas posiciones, 1_D es neutro para el producto positivo sobre α positiva. La inclusión recíproca usa `em` para un factor positivo y densidad dentro de (0, 1) o (x/a, 1), según el signo de x. |
| 6.6.5 | `TA_THM_00044_dedMul_one` | Para α ∈ D, ambas leyes de unidad del producto signado. Usa `em` para tricotomía. El caso negativo usa el producto positivo de −α y la involución. |
| 6.7.1 | `dedPositiveInv`, `TA_DEF_00099_mem_positiveInv_iff` | Un q ∈ ℚ entra si q ≤ 0 o si hay s ∈ ℚ positivo y exterior con `RatInv s si` y q < si. La definición se separa en ℚ. |
| 6.7.2 | `TA_PRO_00098_positiveInv_mem`, `positive_exterior_inverse` | Para α ∈ P, `dedPositiveInv α ∈ P`. Cero está dentro. El recíproco de un positivo interior queda fuera. Se usa `em` para obtener testigos de α y densidad para subir dentro del candidato. |
| 6.7.3 | `positiveInvFunction`, `mem_positiveInvGraph_iff`, `TA_DEF_00100_positiveInvFunction_isTriple`, `positiveInv_value_iff` | El triple P → P evalúa a `dedPositiveInv α`. La totalidad recibe `em`. La evaluación con pertenencias explícitas no usa `em`. |
| 6.7.4 | `TA_THM_00045_positive_inverse_law`, `positive_inverse_product_witness`, `boundary_cross_bound` | Para α positiva, ambos productos positivos con su recíproco dan 1_D. Dados x ∈ (0, 1) y un positivo interior c, se elige 0 < h < (1 − x)c y se aplica 6.3.1 con `em` para cruzar la frontera de α. La estimación se obtiene cancelando h y se elige un factor entre x/a y 1/s. Ambas orientaciones se prueban con testigos y conmutatividad racional. |
| 6.7.5 | `TA_PRO_00099_rationalSection_positiveInv` | Para p ∈ ℚ positivo y `RatInv p pi`, el recíproco positivo de su sección es la sección de pi. Usa inversión del orden de positivos y el exterior p, sin `em`. |
| 6.7.6 | `nonzeroCutsTA`, `TA_DEF_00101_mem_nonzeroCuts_iff`, `zero_not_mem_nonzeroCuts` | La pertenencia a N equivale a α ∈ D y α ≠ 0_D, por separación. Se usa desigualdad negativa. |
| 6.7.7 | `dedSignedInv`, `TA_DEF_00102_mem_dedSignedInv_iff`, `TA_DEF_00102_of_positive`, `TA_DEF_00102_of_negative` | El candidato separado en ℚ da `dedPositiveInv α` si α es positiva y el opuesto de `dedPositiveInv (dedNeg α)` si es negativa. Las dos ecuaciones bajo hipótesis de signo no usan `em`. |
| 6.7.8 | `TA_PRO_00100_sign_package`, `TA_PRO_00100_signedInv_mem`, `signedInv_positive`, `signedInv_negative` | Si α ∈ N, el candidato está en N y conserva ambos signos estrictos. `em` da la tricotomía. La no nulidad excluye la rama cero. |
| 6.7.9 | `dedInvValue`, `TA_DEF_00103_dedInvValue_eq`, `dedInvFunction`, `mem_dedInvGraph_iff`, `TA_DEF_00103_dedInvFunction_isTriple`, `dedInv_value_iff` | Entrada y salida del triple son N. Su valor es el candidato signado, y la totalidad usa `em`. El grafo no evalúa en 0_D. La evaluación con entrada y salida tipadas no usa `em`. |
| 6.7.10 | `TA_THM_00046_inverse_law` | Si α ∈ N, `dedMul α (dedInvValue α) = dedOne` y la misma igualdad en el orden inverso. Usa `em`, la ley positiva y, en el caso negativo, la involución del opuesto. |
| 6.7.11 | `dedDiv`, `TA_DEF_00251_dedDiv_eq`, `dedDiv_mem`, `dedDivFunction`, `mem_dedDivGraph_iff`, `TA_DEF_00251_dedDivFunction_isTriple`, `dedDiv_value_iff` | α ÷ β se define como α multiplicado por el inverso de β. El triple tiene dominio D × N y codominio D. Solo el divisor debe ser no nulo. La clausura y la totalidad usan `em`. La evaluación con pertenencias explícitas no usa `em`. |

## §6.8 · Cuerpo ordenado e incrustación racional

| Entrada | Declaraciones Lean | Firma, hipótesis y diferencias |
|---|---|---|
| 6.8.1 | `TA_PRO_00101_translation_package` | Para α, β, γ ∈ D, trasladar por γ preserva y refleja tanto `DedLE` como `DedLT`. La ida se obtiene con testigos de suma. La vuelta usa el opuesto y las leyes aditivas con `em`. |
| 6.8.2 | `TA_COR_00022_difference_positive_iff` | Para α, β ∈ D, `DedLT α β ↔ DedLT dedZero (dedSub β α)`, con `em` mediante traslación. |
| 6.8.3 | `TA_THM_00047_positiveMul_comm` | Para α y β positivas, conmutatividad del producto positivo por permutación de los testigos racionales. No usa `em`. |
| 6.8.4 | `TA_THM_00048_positiveMul_assoc`, `positive_factor_below` | Para α, β y γ positivas, asociatividad del producto positivo, sin `em`. La densidad elige el factor intermedio entre 0 y bc, o entre x/a y bc si x > 0. La inclusión inversa se obtiene ciclando la primera por conmutatividad. |
| 6.8.5 | `TA_THM_00049_positiveMul_distrib`, `positiveMul_distrib_of_zero_mem`, `positive_sum_repair_left`, `strict_sum_split` | Para α, β y γ positivas, distributividad de α por izquierda. `em` extrae las pertenencias de 0 a β y γ. Con esos testigos, la variante positiva prescinde de `em`. La densidad repara sumandos para hacerlos positivos y separa x − ac de ab. |
| 6.8.6 | `TA_LEM_00026_neg_add` | Para α, β ∈ D, el opuesto de α + β es la suma de los opuestos. Usa cancelación, con `em`. |
| 6.8.7 | `TA_LEM_00027_product_signs` | Para α, β ∈ D, negar un factor niega el producto y negar los dos lo conserva. La prueba separa los signos de ambas cortaduras bajo `em`. |
| 6.8.8 | `TA_PRO_00102_positive_factor_distrib` | Para α positiva y β, γ ∈ D, distributividad por izquierda. Cubre cero, dos positivos, dos negativos y los dos órdenes de signos mixtos, con `em`. |
| 6.8.9 | `TA_THM_00050_dedMul_comm` | Para α, β ∈ D, conmutatividad general. Se permutan los disyuntos en la prueba de pertenencia al candidato signado, sin decidir signos y sin `em`. |
| 6.8.10 | `TA_THM_00051_dedMul_assoc` | Para α, β, γ ∈ D, asociatividad general. Resuelve cero y reduce los ocho casos no nulos a asociatividad del producto positivo y las reglas de signo. Recibe `em`. |
| 6.8.11 | `TA_THM_00052_dedMul_distrib` | Para α, β, γ ∈ D, distributividad por izquierda y por derecha. Usa `em`. La segunda se deduce por conmutatividad. |
| 6.8.12 | `TA_THM_00053_dedekind_field`, `CutAdd`, `CutMul` | `IsFieldFoundational D dedZero dedOne CutAdd CutMul`, con `em`. Las relaciones expresan los resultados de `dedAdd` y `dedMul`. |
| 6.8.13 | `TA_PRO_00103_order_compatible` | La traslación preserva el orden y el producto de dos cortaduras no negativas es no negativo. `em` distingue cero de positividad estricta en la segunda ley. |
| 6.8.14 | `TA_THM_00054_dedekind_orderedField` | `IsOrderedFieldFoundational D dedZero dedOne CutAdd CutMul DedLE`, con `em`. Combina el cuerpo, el orden total y las dos reglas de compatibilidad. |
| 6.8.15 | `TA_COR_00023_orderedField_embedding`, `dedekindEmbedding_orderedFieldTriple`, `IsOrderedFieldEmbeddingTriple` | El puente identifica la incrustación con el predicado del capítulo 4 para ι. Sus cláusulas de evaluación conservan cero, unidad, suma y producto, y preservan y reflejan el orden. Usa `em` para el cuerpo ordenado de destino. |
| 6.8.16 | `TA_COR_00024_rationalSection_inv`, `dedekindEmbedding_preserves_inv`, `rationalSection_div`, `TA_COR_00138_rational_division_0010`, `dedekindEmbedding_preserves_div` | Para `RatInv p pi`, los valores de ι en p y pi son entrada y salida del inverso canónico N → N. La relación `RatInv` ya exige p no nulo. La afirmación de división que sigue a la entrada se transporta también a ι. `RatDiv` exige dos racionales con divisor no nulo y la conclusión evalúa el triple D × N → D. Se conservan los lemas históricos de compatibilidad por secciones y `em`. |

## §6.10 · Control fundacional

### Densidad y arquimedianidad de ℚ

La densidad da racionales intermedios al reconstruir la suma de secciones (6.1.5), al subir en el opuesto (6.3.3), al escoger un paso para el opuesto aditivo (6.3.5), y al controlar los testigos de productos, unidad, recíprocos y distributividad positiva (6.4.5, 6.4.8, 6.6.4, 6.7.2, 6.7.4, 6.8.4–5). Todos esos puntos están en ℚ.

La aplicación directa de la arquimedianidad racional está en `TA_LEM_00022_boundary_approximation` (6.3.1). Si no hubiera un salto de un miembro a un exterior al sumar h > 0, la cortadura sería cerrada bajo ese paso. A partir de a₀ interior, la inducción en `omegaTA` mantendría a₀ + n̂h dentro para cada numeral racional n̂. Para u exterior se forma q = (u − a₀)/h. `TA_THM_00031_rational_archimedean` da n con q < n̂. Tras multiplicar por h y trasladar por a₀ se obtiene u < a₀ + n̂h, lo que fuerza u dentro por clausura inferior. El lema usa `em` para extraer los testigos y pasar de la ausencia de salto a la clausura por h. No usa densidad en su propia prueba. La ley del opuesto aditivo y el producto con el recíproco positivo reutilizan después ese lema.

### Separación, axiomas y alcance efectivo

Las operaciones se construyen por separación en ℚ y sus grafos por separación en productos de los portadores tipados. Las pruebas obtienen testigos locales de existencias proposicionales y conservan `em` donde se extraen de condiciones negativas o se separan los signos de una cortadura arbitraria. La tricotomía de cortaduras es una disyunción proposicional. Las operaciones extensionales del capítulo no proporcionan un algoritmo uniforme sobre presentaciones arbitrarias de cortaduras.

La cadena aritmética histórica hasta `Dedekind.EmbeddingField` no importa la completitud de Dedekind, el modelo de Cauchy ni `Abstract`. Sí importa `Rationals.NoSupremumSqrtTwo` y emplea auxiliares locales de orden y aritmética racional de ese módulo. La prueba de que S₂ carece de supremo racional no interviene. El puente de 6.8.15 importa `Abstract.Chapter04Completion` para reutilizar la definición `IsOrderedFieldEmbeddingTriple` y su adaptador de grafos. Ese adaptador transporta las leyes algebraicas y de orden y no aplica resultados de completitud. Los dos corolarios históricos con ruta `Chapter7_0010/Chapter6Corollaries0010.lean` solo importan `Dedekind.EmbeddingField` y prueban unicidad del opuesto y compatibilidad de división con las leyes de este capítulo.

## Contexto

- §6.0 motiva el paso del orden a la aritmética.
- §6.9 recapitula la construcción. Anuncia el candidato a supremo. Su prueba y el cotejo del capítulo 7 quedan fuera de este hito.

La [auditoría del capítulo](../tests/Chapter06Audit.lean) verifica las 16 declaraciones nuevas y casos de uso sobre los triples certificados. Para controlar la cadena aritmética recorre los tipos y cuerpos de las declaraciones usadas a partir de las leyes principales y de los puentes. Comprueba que no se recurre a la completitud, a Cauchy ni a ℝ de Mathlib, y localiza la llamada directa a la arquimedianidad racional en el lema de frontera.
