# Cotejo formal del capítulo 1 · Los números naturales

El cotejo cubre las **59 entradas numeradas** del capítulo 1 del manuscrito
canónico (`TA-0004`), distribuidas en 10, 9, 9, 7, 9 y 15 entradas de
§1.1 a §1.6. A las 57 entradas de la [edición pública inicialmente cotejada](https://matematicaabierta.cl/libros/capitulos/tratado-de-analisis-capitulo-1-los-numeros-naturales.html)
se añaden la proposición 1.2.2 bis y el corolario 1.3.9. Ambos resultados
ya disponían de demostración en Lean.

Los nombres abreviados se refieren a declaraciones de `TratadoAnalisis.Naturals`
salvo que se indique otro espacio de nombres. Se cotejan los enunciados
sobre conjuntos y grafos. No se exige que cada prueba de Lean reproduzca
el orden de todos los pasos del manuscrito.

## §§1.1–1.3 · Construcción, Peano y recursión

| Entrada | Declaración o convención | Correspondencia |
|---|---|---|
| 1.1.1 | `∅`, `omegaTA_isInductive.1` | Cero como conjunto vacío, miembro de los naturales del tratado. |
| 1.1.2 | `Foundational.succ` | Sucesor por inserción de un conjunto en sí mismo. |
| 1.1.3 | `IsInductive` | Cero y cierre por sucesor. |
| 1.1.4 | `TA_PRO_00019_exists_inductive` | Realización del principio de infinito con el testigo `ZFSet.omega` de Mathlib, sin axioma local nuevo. |
| 1.1.5 | `omegaKernel`, `mem_omegaKernel` | Intersección acotada de subconjuntos inductivos mediante separación. |
| 1.1.6 | `TA_PRO_00020_omegaKernel_isInductive`, `mem_omegaKernel` | Si `I` es inductivo, también lo es su núcleo. Si `hx : x ∈ omegaKernel I`, entonces `(mem_omegaKernel.mp hx).1` prueba `x ∈ I`. Así se obtiene además la inclusión en el ambiente. |
| 1.1.7 | `TA_THM_00006_omegaKernel_minimal` | Dados dos conjuntos inductivos `I` y `J`, se tiene `omegaKernel I ⊆ J` sin exigir `J ⊆ I`. La prueba aplica 1.1.5 a la intersección inductiva `I ∩ J`. |
| 1.1.8 | `TA_THM_00007_omegaKernel_independent` | Igualdad de los núcleos de dos ambientes inductivos. |
| 1.1.9 | `omegaTA`, `omegaTA_eq_kernel`, `omegaTA_isInductive`, `omegaTA_minimal` | Portador conjuntista canónico en el repositorio. |
| 1.1.10 | `TA_THM_00008_induction`, `omegaTA_set_induction` | Forma predicativa y forma por subconjuntos. |
| 1.2.1 | `IsTransitive` | Clausura hacia abajo respecto de pertenencia. |
| 1.2.2 | `TA_PRO_00021_transitive_irreflexive` | Transitividad como conjunto e irreflexividad de pertenencia. |
| 1.2.2 bis | [`OrderedArithmetic.TA_PRO_00428_nat_subset_and_zero_mem_succ`](../TratadoAnalisis/Naturals/OrderedArithmetic.lean) | Para todo `n ∈ omegaTA`, se prueban conjuntamente `n ⊆ omegaTA` y `∅ ∈ succ n`. La primera cláusula expresa la transitividad de `omegaTA`. |
| 1.2.3 | `TA_PRO_00022_succ_closed` | Clausura del portador por sucesor. |
| 1.2.4 | `TA_PRO_00023_succ_ne_zero` | Ningún sucesor es vacío, aun para un conjunto no natural. |
| 1.2.5 | `TA_THM_00009_succ_injective` | Sucesor inyectivo en el portador. |
| 1.2.6 | `TA_THM_00010_peano` | Paquete de propiedades de Peano. |
| 1.2.7 | `TA_THM_00011_predecessor` | Para `n ∈ omegaTA`, o bien `n = ∅`, o bien existe un único `m ∈ omegaTA` con `n = succ m`. |
| 1.2.8 | `succ ∅`, definicionalmente `natEncode 1` | Notación de la unidad. |
| 1.3.1 | `restrictGraphFoundational`, `restrictGraphFoundational_eq_inter` | Restricción como intersección con el producto cartesiano fundacional. |
| 1.3.2 | `TA_PRO_00024_restriction_foundational`, `restrictGraphFoundational_exists_unique` | Único grafo funcional en el subdominio con los mismos valores. |
| 1.3.3 | `IsFiniteApproximation`, `finiteApproximation_isFunc`, `finiteApproximation_zero`, `finiteApproximation_step` | Fragmento del grafo definido en un sucesor, con condición inicial y paso. |
| 1.3.4 | `TA_LEM_00004_extension_unique`, `newPair_forced_by_recursion`, `oldPair_mem_anyExtension_iff` | Extensión única. Se conservan los pares antiguos y el par nuevo tiene valor forzado. |
| 1.3.5 | `TA_THM_00012_finite_approximations` | Existencia y unicidad por inducción. |
| 1.3.6 | `TA_LEM_00005_coherence` | Para dos aproximaciones de los mismos datos, los valores coinciden en cada índice común. La prueba procede por inducción sobre ese índice. Lean pide explícitamente que el índice sea natural, lo que se sigue de 1.2.2 bis para el dominio de una aproximación. |
| 1.3.7 | `TA_THM_00013_global_recursion`, `globalRecursionGraph` | Existencia y unicidad global por fragmentos. La separación se acota en un ambiente de pares y verifica sus coordenadas. |
| 1.3.8 | `TA_COR_00002_parameterized_recursion`, `parameterizedRecursionGraph` | Dados los grafos funcionales de `b : P → X` y `r : P × X → X`, hay un único grafo de `F : P × ℕ → X` con `F(p,0) = b(p)` y `F(p,S(n)) = r(p,F(p,n))`. El parámetro permanece fijo. |
| 1.3.9 | [`Recursion.IsIndexedRecursive`, `Recursion.TA_COR_00139_indexed_recursion`](../TratadoAnalisis/Naturals/IndexedRecursion.lean) | Dados `x₀ ∈ X` y un triple funcional `h : ℕ × X → X`, existe un único triple `f : ℕ → X` con `f(0) = x₀` y `f(S(n)) = h(n,f(n))` para cada natural `n`. El índice cambia en cada paso. |

En 1.2.2 bis (`TA-PRO-00428`), Lean reúne dos inducciones previas.
La primera se encuentra en [`omega_member_of_member_nat_manual`](../TratadoAnalisis/Abstract/PrimeGridLeastIndex0009.lean)
y la segunda en [`zero_mem_succ_of_nat`](../TratadoAnalisis/Naturals/Recursion.lean).
Esta última justifica la evaluación en cero de las aproximaciones de 1.3.3.

En 1.2.7, «no nulo» califica al natural al que se le toma el
predecesor. El predecesor de la unidad es precisamente cero.

En §§1.3.1–1.3.8 la presentación por grafos fija el dominio y el codominio
mediante `IsFuncFoundational`. En 1.3.9 (`TA-COR-00139`), el paso y la
solución son triples conjuntistas. `IsIndexedRecursive` expresa las ecuaciones
mediante `FunctionValue`. La prueba aplica 1.3.7 al estado ampliado
`(n,x)`, con paso `(S(n),h(n,x))`, y proyecta la segunda coordenada por
la regla unívoca de 0.6.3 bis. La [auditoría de recursión indexada](../tests/IndexedRecursionAudit.lean)
despliega la firma y comprueba el ejemplo `X = ℕ`, `x₀ = 0`, `h(n,x) = n`.
Con el mismo valor previo cero se obtienen `f(1) = 0` y `f(2) = 1`.

## §§1.4–1.5 · Suma y producto

`NatAddRel a b c` y `NatMulRel a b c` afirman que el par de la
entrada ordenada `(a,b)` y el valor `c` pertenece al grafo canónico.
Los nombres de salida en las firmas no cambian ni reimplementan los
grafos. Las dos definiciones recursivas prueban existencia y unicidad
del grafo sobre el producto de `omegaTA` consigo mismo. Las leyes
aritméticas comparan los valores de esos grafos. En 1.4.6, por ejemplo,
`NatAddRel a c z` y `NatAddRel b c z` implican `a = b` para naturales
`a`, `b` y `c`. Las correspondencias con `Nat` usan códigos locales de los
argumentos, sin definir una inversa computable de `natEncode`.

| Entrada | Declaración | Correspondencia |
|---|---|---|
| 1.4.1 | `TA_DEF_00036_addition` | Grafo funcional y ecuaciones recursivas en el segundo argumento. |
| 1.4.2 | `natAdd_zero_left` | Cero neutro por la izquierda. |
| 1.4.3 | `natAdd_succ_left` | Desplazamiento por sucesor en el primer argumento. |
| 1.4.4 | `natAdd_assoc` | Asociatividad sobre el grafo. |
| 1.4.5 | `natAdd_comm` | Conmutatividad sobre el grafo. |
| 1.4.6 | `natAdd_cancel_right` | Cancelación de un sumando común por la derecha. |
| 1.4.7 | `natAdd_zero_iff` | La suma es cero exactamente cuando ambos sumandos son cero. |
| 1.5.1 | `TA_DEF_00037_multiplication` | Grafo funcional y ecuaciones recursivas en el segundo argumento. |
| 1.5.2 | `natMul_zero_left` | Absorción por cero a la izquierda. |
| 1.5.3 | `natMul_succ_left` | Producto con el sucesor del primer argumento. |
| 1.5.4 | `natMul_one_right`, `natMul_one_left` | Unidad en ambas posiciones. |
| 1.5.5 | `TA_THM_00016_mul_add` | Distributividad en el segundo factor. |
| 1.5.6 | `TA_THM_00017_mul_assoc` | Asociatividad del producto. |
| 1.5.7 | `TA_THM_00018_mul_comm` | Conmutatividad del producto. |
| 1.5.8 | `TA_THM_00016_mul_add`, `natAdd_mul` | Ambas distributividades. |
| 1.5.9 | `natMul_zero_iff` | El producto es cero exactamente cuando se anula algún factor. |

`Structural` ya daba leyes de suma en el tipo auxiliar `TANat`.
Los puentes del cotejo se formulan en `ZFSet` y verifican las
operaciones de las definiciones 1.4.1 y 1.5.1.

## §1.6 · Orden y búsqueda finita

| Entrada | Declaración | Correspondencia |
|---|---|---|
| 1.6.1 | `Integers.Order.NatLETA`, `AbstractCompleteness.Manual0008.StrictFromLeManual` | `NatLETA m n` incluye la pertenencia de ambos argumentos a `omegaTA` y exige un natural `k` con `NatAddRel m k n`. El orden estricto añade `m ≠ n`. |
| 1.6.2 | `TA_THM_00020_nat_total_order.1` y `.2.2.1` | Reflexividad y transitividad en el portador. |
| 1.6.3 | `TA_THM_00020_nat_total_order.2.1` | Antisimetría en el portador. |
| 1.6.4 | `TA_THM_00019_nat_total` | Comparabilidad. |
| 1.6.5 | `TA_THM_00020_nat_total_order` | Las cuatro condiciones del orden total. |
| 1.6.6 | `natAdd_le_add_right`, `natAdd_lt_add_right` | Traslación monótona y estrictamente monótona. |
| 1.6.7 | `TA_PRO_00170_nat_trichotomy`, `compareNatCodes`, `TA_PRO_00170_compare_codes_spec` | Tricotomía con exclusión mutua. El algoritmo compara códigos naturales suministrados. |
| 1.6.8 | `natMul_le_mul_right`, `natMul_lt_mul_right` | Multiplicar a la derecha por un natural conserva el orden. Para conservar el orden estricto se exige que ese factor sea distinto de cero. |
| 1.6.9 | `natLETA_iff_subset` | Orden aritmético e inclusión. La prueba usa 1.6.12 ya disponible, no establece 1.6.12 a partir de 1.6.9. |
| 1.6.10 | `natStrict_iff_proper_subset` | Estricto como inclusión con desigualdad. |
| 1.6.11 | `mem_add_succ` | El sumando pertenece a su suma con un sucesor. |
| 1.6.12 | `TA_THM_00021_strict_iff_mem` | Estricto como pertenencia. |
| 1.6.13 | `TA_THM_00022_nat_well_order` | Para `A ⊆ omegaTA` con `A ≠ ∅`, el tercero excluido explícito permite extraer un testigo. El mínimo pertenece a `A` y es menor o igual que cada miembro de `A`. |
| 1.6.14 | `nat_well_order_of_decidable_membership`, `firstNatCode_minimum` | Para un subconjunto habitado con decisión local, se obtiene un mínimo en el sucesor del testigo. |
| 1.6.15 | `natStrongInduction` | Inducción ordinaria aplicada al predicado sobre todos los menores, sin buen orden ni tercero excluido global. |

En 1.6.14 se dan `A ⊆ omegaTA`, un testigo `a ∈ A` y la disyunción
`n ∈ A ∨ n ∉ A` para cada natural. Para la versión ejecutable,
`firstNatCode` recorre desde cero hasta el código de la
cota inclusive con un test booleano suministrado. `firstNatCode_spec`
prueba que devuelve el primer acierto, o que no los hay en ese tramo.
La disyunción de pertenencia basta para probar, dentro de una
proposición, la existencia de un test correcto en un prefijo finito.
Eso no convierte una demostración de esa disyunción en un programa
que decida la pertenencia a un `ZFSet` arbitrario.

## Alcance y verificación

§1.0 fija la posición deductiva. §1.7 recapitula los resultados,
§1.8 presenta las referencias y §1.9 anticipa la construcción de
enteros. Esos apartados no añaden enunciados al inventario.

El cotejo preserva la representación y las declaraciones históricas.
Algunos módulos históricos de orden natural ya importan módulos
posteriores, entre ellos `Integers.Order`. No se certifica una
reorganización de esa cadena de imports.

La [auditoría del capítulo](../tests/Chapter01Audit.lean) elabora los
cuatro módulos de puentes, comprueba ejemplos de la búsqueda y se
ejecuta con el verificador acumulativo. El algoritmo se audita sin
axiomas. Para los puentes se admite únicamente `propext` y
`Quot.sound`. No se modifica el corte certificado de v0.2.0.
