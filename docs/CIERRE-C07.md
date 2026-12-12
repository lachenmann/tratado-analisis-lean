# Cotejo formal del capítulo 7 · Completitud de los reales de Dedekind

Las doce filas siguen el orden de los §§7.1–7.5 de [Completitud de los reales de Dedekind](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-7-completitud-de-los-reales-de-dedekind.html) (`TA-0010`). El cotejo corresponde a la [segunda lectura, v1.1.4](https://github.com/lachenmann/matematica-abierta/pull/374). El §7.0 plantea el problema del supremo y el §7.6 prepara el paso a la construcción de Cauchy. La segunda columna recoge los nombres cortos de las declaraciones, incluidos los auxiliares que permiten comparar las pruebas.

Escribimos $D=\mathbb R_D$ (`dedekindCutsTA`), $Q=\mathbb Q$ (`rationalsTA`) y $\iota=\iota_D$ (`dedekindEmbeddingFunction`). El valor de $\iota$ en $q\in Q$ es la sección $\delta_q$. La suma y el producto conservan los grafos del [capítulo 6](CIERRE-C06.md). El parámetro `em` expresa el tercero excluido, `∀ p : Prop, p ∨ ¬p`. Su presencia en una firma indica una hipótesis de esa prueba.

## §§7.1–7.4 · De la unión a la completitud

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 7.1.1 | `TA_PRO_00104_upper_iff_subset_0010`, `IsUpperBound`, `DedLE` | Para $A\subseteq D$ y $\beta\in D$, ser cota superior equivale a contener cada $\alpha\in A$. Las dos hipótesis garantizan las pertenencias a $D$ que exige el orden. |
| 7.2.1 | `DedSupUnion0010`, `TA_DEF_00104_union_eq_0010`, `mem_dedSupUnion_iff_0010`, `TA_DEF_00104_union_subset_rationals_0010` | La unión es `ZFSet.sUnion A` por definición. Para todo $A$ se tiene $q\in\bigcup A\iff\exists\alpha\in A\;(q\in\alpha)$. La hipótesis $A\subseteq D$ permite concluir $\bigcup A\subseteq Q$. |
| 7.3.1 | `dedSupDomain`, `mem_dedSupDomain_iff`, `dedSupUnion_mem_cuts`, `TA_PRO_00105_union_is_cut_manual`, `mem_dedSupDomain_iff_inhabited` | Si $A\subseteq D$, $A\ne\varnothing$ y existe una cota superior en $D$, entonces $\bigcup A\in D$. La prueba sobre el dominio conserva la no vaciedad negativa y prescinde de `em`. La prueba histórica usa `em` para obtener dos testigos. La cota garantiza que la unión es propia. |
| 7.4.1 | `dedSupUnion_isSupremum`, `TA_THM_00055_union_is_lub_manual`, `supremum_iff_dedekind_lub_0010`, `IsSupremum`, `IsLeastUpperBoundDedekind`, `dedSupGraph`, `dedSupFunction`, `dedSupFunction_isTriple`, `dedSupFunction_value_iff_union`, `dedSupFunction_value_iff_supremum`, `dedSupFunction_value_of_inhabited` | Bajo las hipótesis de 7.3.1, la unión contiene cada miembro de $A$ y está contenida en cualquier cota superior. Esto prueba la propiedad de supremo sin `em`. La variante histórica hereda `em` de su prueba de 7.3.1. Los dos predicados de supremo son equivalentes para todo $A,s$. |
| 7.4.2 | `TA_THM_00056_dedekind_complete_0010`, `TA_THM_00054_dedekind_orderedField`, `HasSupremumProperty`, `IsCompleteOrderedFieldFoundational` | Se reúnen la estructura de cuerpo ordenado y la propiedad del supremo para todas las familias admisibles. La demostración de Lean pasa `em` al teorema de cuerpo ordenado y a la prueba histórica del supremo. |

### El dominio y la evaluación del supremo

El [módulo del supremo](../TratadoAnalisis/Dedekind/Chapter07Supremum.lean) define por separación en $\mathcal P(D)$ el conjunto $\mathcal S_D$ de las familias admisibles. La condición completa es

$$
A\in\mathcal S_D
\iff A\subseteq D\ \land\ A\ne\varnothing\ \land
\exists b\in D\;\forall\alpha\in A\;(\alpha\subseteq b).
$$

La tercera condición ya expresa la existencia de una cota superior. La segunda, en cambio, es una negación. Para probar $\bigcup A\ne\varnothing$ supongamos que la unión es vacía. Cada $\alpha\in A$ sería vacía, en contradicción con la definición de cortadura. Se seguiría $A=\varnothing$. Este argumento evita extraer un miembro de $A$ y luego un racional de ese miembro, los dos pasos clásicos de la [prueba histórica](../TratadoAnalisis/Dedekind/UnionManual0008.lean). Si, además de $A\subseteq D$ y de la existencia de una cota superior, se dispone de $\exists\alpha\;(\alpha\in A)$, se deduce $A\ne\varnothing$ sin `em` y se evalúa el mismo triple. En el criterio de dominio con testigo, la dirección que pasa de la desigualdad a la existencia usa `em`.

El texto separa los pares en $\mathcal S_D\times D$. Lean usa [`mapGraph`](../TratadoAnalisis/Foundations/RelationalFunctions.lean) y separa en un conjunto ambiente de pares, imponiendo las dos pertenencias en la fórmula. El grafo resultante consta exactamente de los pares $\langle A,s\rangle$ con $A\in\mathcal S_D$, $s\in D$ y $s=\bigcup A$. La proposición 7.3.1 da la totalidad y la igualdad fija el valor. Así se forma el triple $\langle\mathcal S_D,\langle D,G_{\sup,D}\rangle\rangle$ sin elegir cotas para todas las familias.

Para cualesquiera $A,s$, escribamos $V(A,s)$ por `FunctionValue dedSupDomain dedekindCutsTA dedSupFunction A s`. Los dos criterios de evaluación conservan el dominio en el segundo miembro.

$$
\begin{aligned}
V(A,s)&\iff A\in\mathcal S_D\ \land\ s=\bigcup A,\\
V(A,s)&\iff A\in\mathcal S_D\ \land\ s\text{ es supremo de }A\text{ en }D.
\end{aligned}
$$

En la implicación de derecha a izquierda del segundo criterio, la minimalidad de ambos supremos y la antisimetría dan $s=\bigcup A$. La [equivalencia de predicados](../TratadoAnalisis/Chapter7_0010/SupremumBridge0010.lean) entre `IsSupremum D A DedLE s` e `IsLeastUpperBoundDedekind A s` se limita a reagrupar las condiciones de cota y minimalidad. La [prueba de completitud](../TratadoAnalisis/Chapter7_0010/Completeness0010.lean) la aplica a la unión explícita.

## §7.5 · Consecuencias

| Entrada | Declaraciones Lean | Correspondencia |
|---|---|---|
| 7.5.1 | `TA_COR_00025_dedekind_infimum_0010`, `TA_PRO_00076_infimum_from_supremum_manual`, `IsLowerBound`, `IsInfimum` | Si $A\subseteq D$, $A\ne\varnothing$ y existe una cota inferior en $D$, la aplicación de 4.6.2 con `em` da un ínfimo en $D$, el opuesto del supremo de $-A$. |
| 7.5.2 | `TA_COR_00026_dedekind_archimedean_0010`, `TA_THM_00037_archimedean_editorial_manual`, `IsArchimedeanGraphEditorialManual` | La aplicación de 4.6.3 con `em` muestra que para todo $x\in D$ hay un natural $n$ y un valor $y$ del grafo canónico de numerales en $n$ con $x<_D y$. |
| 7.5.3 | `TA_PRO_00106_dedekind_completion_0010`, `IsOrderedCompletionRelational0010`, `dedekind_rational_ordered_completion`, `IsRationalOrderedCompletion`, `dedekindEmbedding_orderedFieldTriple` | Con `em` se reúnen la completitud de $D$ y las leyes de la incrustación. La versión histórica explicita la sección, el grafo y el triple. La definición de 4.8.2 expresa esas leyes sobre el mismo triple $\iota$. La densidad se deduce después. |
| 7.5.4 | `TA_COR_00027_rational_section_dense_0010`, `TA_COR_00027_rational_graph_image_dense_0010`, `dedekind_embedding_image_dense`, `dedekind_embedding_between`, `dedekindEmbeddingImage`, `rationalOrderedCompletion_between` | Las formulaciones con secciones, con la imagen del grafo y con la imagen del triple coinciden. Dados $x,y\in D$ con $x<_D y$, la aplicación de 4.8.3 con `em` da $q\in Q$ y $z\in D$ con `FunctionValue Q D ι q z` y $x<_D z<_D y$. |
| 7.5.5 | `TA_LEM_00028_cut_mem_iff_section_lt_0010`, `dedekindEmbedding_lt_of_cut_mem`, `cut_mem_iff_dedekindEmbedding_lt`, `dedekindEmbedding_value_iff`, `subset_failure_witness` | Para $\alpha\in D$, $q\in Q$ y $z=\iota(q)$, la pertenencia $q\in\alpha$ implica $z<_D\alpha$ sin `em`. El propio $q$ distingue las cortaduras. La vuelta usa `em` para pasar de $\alpha\nsubseteq\delta_q$ a un $x\in\alpha\setminus\delta_q$. Basta entonces la tricotomía racional. |
| 7.5.6 | `positive_square_two_exists_unique_0010`, `positive_square_two_exists_unique`, `IsPositiveCut`, `positive_cut_mem_iff_square_mem_0010`, `positive_cut_square_injective_0010`, `dedMul_value_iff`, `alphaTwoMemCodes`, `alphaTwoMemCodes_spec`, `alphaTwoMemCodes_respects_ratRel` | Con `em` existe una única cortadura $\rho\in D$ con $0_D<_D\rho$ y $\rho^2=\delta_2$. El texto toma el supremo de $E_2$. Lean presenta directamente $\alpha_2$ y prueba la inyectividad del cuadrado entre cortaduras positivas. |
| 7.5.7 | `alphaTwo_positive_irrational_square_two_0010`, `positive_square_two_eq_alphaTwo_0010`, `alphaTwo_positive_irrational_square_two`, `positive_square_two_eq_alphaTwo`, `alphaTwo_square_eq_section_two_0010`, `alphaTwo_square_subset_section_two_0010`, `section_two_subset_alphaTwo_square_0010`, `pellPair`, `pell_invariant`, `pell_fraction_square_cofinal`, `quadratic_cofinality_proved_0010` | Lean demuestra con `em` que $\alpha_2\in D$ es positiva, tiene cuadrado $\delta_2$ y difiere de toda sección racional. Un segundo teorema identifica con $\alpha_2$ cualquier raíz positiva de $\delta_2$. El texto obtiene la identificación por 7.5.5 y extensionalidad. |

La [completación y la densidad](../TratadoAnalisis/Dedekind/Chapter07Completion.lean) se refieren a la imagen `functionImage Q D ι Q`. El [lema de posición](../TratadoAnalisis/Dedekind/Chapter07CutPosition.lean) permite recuperar del valor intermedio un racional $q\in y\setminus x$. En efecto, $\iota(q)<_D y$ da $q\in y$. Si $q\in x$, se seguiría $\iota(q)<_D x$, en contradicción con $x<_D\iota(q)$.

### Dos demostraciones para la raíz positiva de dos

**Por completitud.** En 7.5.6, $s=\sup_D E_2$ para $E_2=\{x\in D:0_D\le_D x,\;x^2<_D\delta_2\}$. Si $s^2<_D\delta_2$, una perturbación positiva suficientemente pequeña de la copia racional produce un miembro de $E_2$ mayor que $s$. Si $\delta_2<_D s^2$, la perturbación hacia abajo produce una cota superior menor que $s$. La monotonía estricta del cuadrado en los positivos da la unicidad. El corolario compara después los miembros racionales de $s$ y $\alpha_2$. El §7.6 deduce también que $\bigcup\iota[S_2]=\sup_D E_2$. La auditoría del capítulo no incluye un ejemplo para esta última igualdad.

**Por cofinalidad de cuadrados racionales.** La demostración de Lean, recogida en el §7.6 para la igualdad del cuadrado, parte de $\alpha_2$. Si $a,b$ son miembros positivos de esa cortadura, entonces $ab\le\max(a^2,b^2)<2$. Así se obtiene la [inclusión superior](../TratadoAnalisis/Chapter7_0010/AlphaTwoSquareUpper0010.lean). Para la inclusión inversa, la [prueba de Pell](../TratadoAnalisis/Chapter7_0010/N05PositiveSquareUniqueness.lean) parte de $(a_0,b_0)=(1,1)$ y usa

$$
(a_{n+1},b_{n+1})=(3a_n+4b_n,\,2a_n+3b_n),
\qquad a_n^2+1=2b_n^2.
$$

Dado $q\in Q$ con $q<2$, la [arquimedianidad racional](../TratadoAnalisis/Rationals/Archimedean.lean) y $b_n\ge n+1$ dan un índice con $b_n^2>1/(2-q)$. Para $p=a_n/b_n$ se tiene $p>0$ y $q<p^2<2$. El mismo $p\in\alpha_2$ sirve de testigo en los dos factores del producto positivo. La cofinalidad se prueba sin `em`. Para pasar al producto de cortaduras con signo, Lean usa `em` en la [identificación con el producto positivo](../TratadoAnalisis/Chapter7_0010/AlphaTwoSquareLower0010.lean) y en la prueba de la cota superior.

Para la unicidad, si $\alpha$ es positiva y $q>0$ es racional, Lean prueba $q\in\alpha\iff q^2\in\alpha^2$. En la vuelta se aplica `em` a $q\in\alpha$. Los racionales no positivos pertenecen a toda cortadura positiva, por la pertenencia del cero y la clausura inferior. Por tanto, dos cortaduras positivas con el mismo cuadrado tienen los mismos miembros. Esta prueba de 7.5.6 utiliza la identidad del cuadrado de $\alpha_2$ que el texto concluye en 7.5.7.

### Alcance de las afirmaciones y de la auditoría

Las pruebas en ZF usan testigos locales y prescinden del axioma de elección. La función supremo no proporciona por sí sola un algoritmo uniforme sobre presentaciones de familias arbitrarias ni una prueba de que sus uniones hereden la localización de los miembros. El [procedimiento del capítulo 5](../TratadoAnalisis/Dedekind/Chapter05AlphaTwo.lean) recibe un nombre racional `FractionCodes` y devuelve un booleano. El teorema `alphaTwoMemCodes_spec` demuestra que `alphaTwoMemCodes p = true` equivale a que la clase de $p$ pertenezca a $\alpha_2$. La respuesta se conserva al cambiar de representante.

Los nombres históricos de `TratadoAnalisis.Chapter7_0010` y `TratadoAnalisis.Dedekind.Manual0008` se conservan. En `TratadoAnalisis.Dedekind` pueden consultarse los alias de [completitud](../TratadoAnalisis/Dedekind/Completeness.lean), [densidad](../TratadoAnalisis/Dedekind/Density.lean) y [raíces cuadradas](../TratadoAnalisis/Dedekind/SquareRoots.lean).

La [auditoría del capítulo](../tests/Chapter07Audit.lean) incluye once ejemplos y dieciséis consultas `#print axioms`. Entre los ejemplos figuran la evaluación en una familia unitaria, la exclusión de la familia vacía y las dos afirmaciones sobre la raíz expresadas mediante los triples de la incrustación y del producto. Las consultas abarcan el supremo, la completación, la densidad y el lema de posición. Para la raíz positiva, `IsPositiveCut α` significa `DedLT dedZero α`. La auditoría identifica `rationalSection ratTwoTA` con el valor de $\iota$ en $2$ y traduce `dedMul α α = rationalSection ratTwoTA` a una evaluación de `dedMulFunction` en $\langle\alpha,\alpha\rangle$.
