# Tratado moderno de Análisis — Formalización en Lean

**Gustav A. Tacheck · [Matemática Abierta](https://matematicaabierta.cl/)**

[![CI](https://github.com/lachenmann/tratado-analisis-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/lachenmann/tratado-analisis-lean/actions/workflows/lean.yml)

El [tomo I](https://matematicaabierta.cl/libros/otros/tratado-de-analisis.html) se puede consultar junto a las [830 fichas de demostración](docs/pruebas/README.md). Cada ficha enlaza el texto con las líneas de Lean correspondientes. El [lector descargable](https://matematicaabierta.cl/libros/otros/tratado-de-analisis-concordancia.zip) incluye la comparación en paralelo, la concordancia inversa y las tablas para revisión.

Este proyecto formaliza resultados del *Tratado moderno de Análisis* en Lean 4. Su objetivo es reconstruir las estructuras numéricas desde fundamentos conjuntistas, con trazabilidad entre los resultados del manuscrito y sus declaraciones formales, en lugar de limitarse a invocar los tipos numéricos estándar de Mathlib.

## El cuerpo de Cauchy (capítulo 9)

El [cotejo del capítulo 9](docs/CIERRE-C09.md) cubre las 47 entradas de la edición pública, incluidas dos notaciones. Los módulos `TratadoAnalisis.Cauchy.Chapter09…` complementan el cociente existente con los grafos de las operaciones y la incrustación de cuerpos ordenados del capítulo 4. La [auditoría](tests/Chapter09Audit.lean) comprueba las dependencias de las demostraciones y el recíproco seguro sobre códigos racionales. El cálculo es término a término y requiere un evaluador de la sucesión.

## Completitud del cuerpo de Cauchy (capítulo 10)

El [cotejo del capítulo 10](docs/CIERRE-C10.md) cubre las 36 entradas de la edición pública. La API `import TratadoAnalisis.Cauchy` conserva las pruebas de completitud secuencial por diagonal, de la propiedad del supremo por encajamiento y de densidad por aproximación del punto medio. Los módulos complementarios `TratadoAnalisis.Cauchy.Chapter10…` se importan individualmente.

En `Chapter10Completion`, `cauchy_rational_ordered_completion` verifica la definición 4.8.2 sobre el cociente y el triple racional del capítulo 9. `Chapter10Density` deduce la densidad de su imagen por §4.8.3. La prueba de completitud se desarrolla independientemente de la de Dedekind.

La enumeración racional es ejecutable. `Chapter10EffectiveDiagonal` construye un nombre del mismo límite cuando se suministran un aproximador uniforme correcto y un módulo exterior evaluable. El selector clásico de índice mínimo, la bisección para un subconjunto arbitrario y el supremo no ofrecen algoritmos uniformes.

La [auditoría del capítulo 10](tests/Chapter10Audit.lean) inspecciona las dependencias de tipos y pruebas, además de los axiomas y los ejemplos de uso. Complementa los controles de `CauchySupremumAudit`, `CauchyCompletionAudit` y `CauchyPublicAPI`. Para regenerar los registros desde una revisión limpia se ejecutan ambos comandos.

```sh
lake build
python3 scripts/check_release_v020.py --regenerate-logs .verification/release
```

El archivo `SOURCE_SHA.txt` de ese directorio identifica la revisión comprobada. El estado de GitHub Actions debe verificarse por separado. La release histórica v0.2.0 conserva el alcance descrito a continuación.

## Dedekind y Cauchy (capítulo 11)

El [cotejo del capítulo 11](docs/CIERRE-C11.md) cubre las 27 entradas de la edición pública. Con `import TratadoAnalisis.Comparison.Isomorphism`, el teorema `TratadoAnalisis.Comparison.canonical_isomorphism` reúne las dos completaciones originales, el isomorfismo de cuerpos ordenados Φ de Cauchy a Dedekind y la igualdad Φ ∘ ι_C = ι_D.

La inversa envía cada cortadura a la clase de su sucesión canónica de frontera. La selección por índice mínimo evita la elección numerable. La [auditoría](tests/Chapter11Audit.lean) comprueba las firmas, los axiomas y las dependencias. El resultado es extensional y no proporciona una conversión computable entre presentaciones arbitrarias.

## Unicidad de la completación ordenada de ℚ (capítulo 12)

El [cotejo del capítulo 12](docs/CIERRE-C12.md) cubre las 38 entradas numeradas. Con `import TratadoAnalisis.Chapter12.Characterization`, el teorema [`unique_completion_isomorphism`](TratadoAnalisis/Chapter12/Uniqueness.lean) prueba que entre dos completaciones de §4.8.2 existe un único isomorfismo de cuerpos ordenados compatible con sus incrustaciones de ℚ.

El transporte envía cada elemento al supremo de la imagen de su traza racional inferior. [`phi_eq_transport`](TratadoAnalisis/Chapter12/Characterization.lean) identifica este transporte de Cauchy a Dedekind con Φ del capítulo 11. La [auditoría](tests/Chapter12Audit.lean) comprueba por separado la independencia de la prueba general y la aplicación a los dos modelos.

## Sucesiones reales (capítulo 13)

El [cotejo del capítulo 13](docs/CIERRE-C13.md) cubre las 76 entradas numeradas que abren la Parte II. Con `import TratadoAnalisis.Chapter13.RealSequences` se dispone de la convergencia por ε, el álgebra y orden de los límites, la convergencia monótona, el criterio de Cauchy, las subsucesiones, Bolzano–Weierstrass y los límites inferior y superior de sucesiones acotadas.

Los teoremas [`cauchy_criterion`, `bolzano_triple` y `graph_singleton_iff`](TratadoAnalisis/Chapter13/RealSequences.lean) aceptan los triples conjuntistas de ω en el cuerpo. La [auditoría](tests/Chapter13Audit.lean) comprueba las dependencias de las pruebas generales y ensaya su aplicación a las realizaciones de Dedekind y Cauchy.

## Series numéricas (capítulo 14)

El [cotejo del capítulo 14](docs/CIERRE-C14.md) vincula las 66 entradas sobre series con sus pruebas en Lean. Con `import TratadoAnalisis.Chapter14.RealSeries` se dispone del criterio de Cauchy por bloques, la serie geométrica, las comparaciones, la condensación, la convergencia absoluta y los criterios de razón, raíz y Leibniz. La [interfaz](TratadoAnalisis/Chapter14/RealSeries.lean) define la suma en el dominio de las series convergentes.

La [auditoría](tests/Chapter14Audit.lean) comprueba, entre otros casos, dos series de comportamiento opuesto cuando los límites de razones y raíces valen uno, la conservación de las sumas absolutamente convergentes por permutaciones y un reordenamiento que cambia una suma condicional.

## Topología de la recta real (capítulo 15)

El [cotejo del capítulo 15](docs/CIERRE-C15.md) enlaza las 79 entradas con sus declaraciones en Lean. La [interfaz](TratadoAnalisis/Chapter15/RealTopology.lean) se importa con `import TratadoAnalisis.Chapter15.RealTopology`. Incluye las operaciones de interior, exterior, clausura, derivado y frontera, así como la clausura secuencial y la base de intervalos con extremos racionales.

La [auditoría](tests/Chapter15Audit.lean) comprueba los casos de inclusión estricta y las aproximaciones desde los dos lados de la frontera en los modelos de Dedekind y Cauchy. El capítulo distingue las construcciones por índice mínimo de las equivalencias generales que requieren la hipótesis de elección numerable de §15.8.9.

## Límites de funciones (capítulo 16)

El [cotejo del capítulo 16](docs/CIERRE-C16.md) enlaza las 40 entradas con sus declaraciones en Lean. La [interfaz](TratadoAnalisis/Chapter16/FunctionLimits.lean) se importa con `import TratadoAnalisis.Chapter16.FunctionLimits`. Incluye el criterio secuencial, el álgebra y el orden de los límites, la composición en su dominio efectivo, los límites laterales y los límites infinitos y en infinito.

La [auditoría](tests/Chapter16Audit.lean) comprueba el criterio de composición con una función que solo tiene límite al restringir su dominio, la selección de infractores por índice mínimo y la reducción de ambas colas al límite por la derecha en cero.

## Continuidad (capítulo 17)

El [cotejo del capítulo 17](docs/CIERRE-C17.md) enlaza las 36 entradas con sus declaraciones en Lean. La [interfaz](TratadoAnalisis/Chapter17/Continuity.lean) se importa con `import TratadoAnalisis.Chapter17.Continuity`. Incluye los criterios de continuidad por límites, sucesiones y preimágenes de abiertos, las operaciones en sus dominios efectivos y la continuidad uniforme.

La [auditoría](tests/Chapter17Audit.lean) comprueba la continuidad uniforme de la raíz cuadrada en las completaciones de Dedekind y Cauchy. El cuadrado en toda la recta y el recíproco en el intervalo (0, 1] muestran qué puede fallar al omitir las cotas globales del producto y el cociente.

## Compacidad y conexidad en la recta (capítulo 18)

El [cotejo del capítulo 18](docs/CIERRE-C18.md) enlaza las 41 entradas con sus declaraciones en Lean. Con `import TratadoAnalisis.Chapter18.Compactness` se dispone de Heine–Borel, Weierstrass, Heine–Cantor, la caracterización de los conexos y el teorema del valor intermedio. En la [interfaz](TratadoAnalisis/Chapter18/Compactness.lean), `closed_segment_range` identifica el recorrido de una función continua sobre un intervalo cerrado no vacío con el intervalo entre sus valores extremos.

La [auditoría](tests/Chapter18Audit.lean) distingue la implicación de compacidad a compacidad secuencial de su recíproco, que recibe explícitamente la elección numerable de reales. También contrasta un par de puntos compacto y disconexo con un intervalo abierto acotado que carece de compacidad.

## Del cálculo diferencial a las series de potencias (capítulos 19–24)

El tramo final del tomo I reúne 251 entradas numeradas en los seis cotejos. Cada interfaz se importa por separado, por ejemplo con `import TratadoAnalisis.Chapter22.Calculus`.

| Cotejo | Entradas | Interfaz | Auditoría |
|---|---:|---|---|
| [19 · Diferenciación](docs/CIERRE-C19.md) | 39 | [Differentiation](TratadoAnalisis/Chapter19/Differentiation.lean) | [C19](tests/Chapter19Audit.lean) |
| [20 · Teoremas fundamentales del cálculo diferencial](docs/CIERRE-C20.md) | 39 | [MeanValue](TratadoAnalisis/Chapter20/MeanValue.lean) | [C20](tests/Chapter20Audit.lean) |
| [21 · Integral de Riemann](docs/CIERRE-C21.md) | 58 | [Riemann](TratadoAnalisis/Chapter21/Riemann.lean) | [C21](tests/Chapter21Audit.lean) |
| [22 · Teorema fundamental del cálculo](docs/CIERRE-C22.md) | 27 | [Calculus](TratadoAnalisis/Chapter22/Calculus.lean) | [C22](tests/Chapter22Audit.lean) |
| [23 · Sucesiones y series de funciones](docs/CIERRE-C23.md) | 41 | [FunctionSeries](TratadoAnalisis/Chapter23/FunctionSeries.lean) | [C23](tests/Chapter23Audit.lean) |
| [24 · Series de potencias](docs/CIERRE-C24.md) | 47 | [PowerSeries](TratadoAnalisis/Chapter24/PowerSeries.lean) | [C24](tests/Chapter24Audit.lean) |

Los dominios se representan sobre el portador del cuerpo ordenado. La derivada exige acumulación y la integral exige integrabilidad. Para usar completitud o tercero excluido hay que proporcionar las hipótesis correspondientes. El [índice de correspondencias](docs/CORRESPONDENCIA.md) distingue los resultados del manuscrito de sus variantes de prueba y de las entradas de notación.

## Compilar el tomo I en PowerShell

Desde la raíz de esta copia, con Git, Python 3 y Lean instalado mediante Elan en el PATH, ejecuta una vez el [script local](scripts/Compilar-TomoI.ps1).

```powershell
pwsh -NoProfile -File .\scripts\Compilar-TomoI.ps1
```

El script comprueba las 1.116 entradas numeradas de los 25 cotejos, ejecuta `lake build` con las versiones fijadas y lanza `python scripts/check_release_v020.py`. Este último revisa el inventario de Git, las pruebas estrictas, los axiomas y las huellas históricas. La ejecución termina con código de error si falla una etapa. Los registros se guardan en una carpeta nueva dentro de `.verification`, cuya ruta se muestra al comenzar. Para ejecutar únicamente Lake, agrega `-SoloCompilar` al comando.

La compilación aprovecha la caché local de Lean y la auditoría completa vuelve a ejecutar las pruebas. También ejecuta `python scripts/check_demostraciones.py` para verificar las fichas del tomo. En una instalación nueva, Elan y Lake pueden necesitar acceso a la red para obtener el compilador y las dependencias. El script se ejecuta sin Codex y no programa tareas.

## Sucesiones racionales y aproximación — v0.2.0

Corte TA-LEAN-0011 C08/R03, cerrado y publicado en [v0.2.0](https://github.com/lachenmann/tratado-analisis-lean/releases/tag/v0.2.0): 185 archivos fuente/configuración y 1230 consultas axiomáticas (278 adicionales). 27 resultados numerados del capítulo 8, la entrada de notación TA-NOT-00019 y el prerrequisito TA-PRO-00014 (29 nodos editoriales en total). Certificación local: 920 trabajos y 156 relecturas; cero nuevas dependencias de Choice y cero sorryAx. Verificación externa: [CI del PR #3, n.º 18](https://github.com/lachenmann/tratado-analisis-lean/actions/runs/45501985381) y [CI de main, n.º 19](https://github.com/lachenmann/tratado-analisis-lean/actions/runs/45512352728), ambas PASS (920 trabajos, 185/185 fuentes/configuraciones, 1230/1230 huellas exactas y 8 comprobaciones estrictas). Commit de la release: `ada56f69a0b375b484193aaa912c93548067994e`. No se afirma la construcción del cuerpo de Cauchy ni la certificación algorítmica global.

- [Alcance y correspondencia C08](docs/TA-LEAN-0011-C08.md)
- [Certificado v0.2.0](certificates/v0.2.0/README.md)

```sh
lake exe cache get
lake build
python3 scripts/check_release_v020.py
```

Se preservan todos los archivos certificados, incluido `lakefile.toml` (versión interna 0.1.2) y el agregador histórico. El número de release y `CITATION.cff` no requieren alterar la configuración de Lake: su contenido está fijado en los manifiestos históricos y la auditoría acumulativa exige su identidad byte a byte. Importar directamente `TratadoAnalisis.Cauchy.SequentialIncompleteness` u otros módulos. Las secciones siguientes conservan el historial de versiones anteriores.

## Hoja de ruta

| Versión | Alcance | Estado |
|---|---|---|
| v0.2.0 | Capítulo 8 — Sucesiones racionales y aproximación | Publicada; núcleo conjuntista certificado |
| v0.3.0 | Capítulo 9 — El cuerpo de Cauchy | [Formalización y cotejo](docs/CIERRE-C09.md) verificados en desarrollo. La certificación de una nueva release queda pendiente. |

Los cotejos de los capítulos 9–24 en desarrollo se mantienen separados de la certificación histórica de v0.2.0.

## Prerrequisitos de Cauchy: v0.1.2

Se incorporan 18 nodos editoriales (aritmética y orden natural, incompletitud de los racionales, valor absoluto, desigualdad triangular, equivalencias de completitud y numerales en cuerpos ordenados), con 94 consultas adicionales. Los módulos nuevos pueden importarse individualmente o mediante `import TratadoAnalisis`.

| Indicador | v0.1.2 |
|---|---:|
| Fuentes Lean, incluidas pruebas | 156 |
| Archivos de fuente y configuración | 159 |
| Consultas axiomáticas | 952 |
| Dependencias de Classical.choice históricas | 65 |
| Dependencias de sorryAx | 0 |

Los cuatro bloques matemáticos han superado sus CI. La certificación de la integración se consulta en GitHub Actions. Véanse [certificado](certificates/v0.1.2/README.md), [correspondencia](docs/CORRESPONDENCIA.md) y [alcance](docs/ALCANCE.md). El núcleo de sucesiones racionales se incorporó en v0.2.0; el cuerpo de Cauchy corresponde al capítulo 9.

Para reproducir desde la revisión de v0.1.2:

```sh
lake exe cache get
lake build
lake env lean TratadoAnalisis/Audit.lean > audit.log
lake env lean tests/PublicAPI.lean > public-api.log
lake env lean tests/Prerequisites.lean > prerequisites.log
lake env lean tests/AbsoluteValue.lean > absolute-value.log
lake env lean tests/CompletenessEquivalences.lean > completeness-equivalences.log
lake env lean tests/NumeralArithmetic.lean > numeral-arithmetic.log
python3 scripts/check_release_v012.py audit.log public-api.log prerequisites.log absolute-value.log completeness-equivalences.log numeral-arithmetic.log
```

## Consolidación histórica: v0.1.1

Interfaces estables en `TratadoAnalisis.Dedekind.Completeness`, `Density`, `SquareRoots` y `Arithmetic`, también disponibles al importar `TratadoAnalisis`. Se preservan los nombres originales y se ofrece [correspondencia de API](docs/CORRESPONDENCIA.md). La versión conserva íntegra la referencia axiomática de v0.1.0 y posee un [manifiesto propio](certificates/v0.1.1/README.md).

Para verificar esta consolidación, desde la etiqueta `v0.1.1` (no desde una versión posterior):

```sh
lake exe cache get
lake build
lake env lean TratadoAnalisis/Audit.lean > audit.log
lake env lean tests/PublicAPI.lean > public-api.log
python3 scripts/check_audit.py audit.log
python3 scripts/check_public_api.py audit.log public-api.log
sha256sum -c certificates/v0.1.1/SHA256SUMS
```

La etiqueta v0.1.0 conserva su significado histórico. Los comandos de reproducción de esa etiqueta se mantienen a continuación.

## Estado inicial: v0.1.0

Instantánea del checkpoint **TA-LEAN-0010**, cerrado el 24 de noviembre de 2026. La cadena fundamental alcanza la construcción de los reales de Dedekind como cuerpo ordenado completo y la existencia y unicidad de la raíz positiva de dos. Para esta última se formaliza una prueba alternativa basada en aproximaciones de Pell.

| Indicador del checkpoint | Valor |
|---|---:|
| Fuentes `.lean` en la instantánea | 142 |
| Consultas `#print axioms` en `TratadoAnalisis/Audit.lean` | 833 |
| Consultas con axiomas / sin axiomas | 829 / 4 |
| Consultas históricas con `Classical.choice` | 65 |
| Consultas con `sorryAx` | 0 |
| Nodos editoriales del último checkpoint | 12 |

Estas cifras no son un recuento de teoremas distintos del manuscrito ni una afirmación de que todo el tratado esté formalizado. La cobertura de los capítulos iniciales tiene distintos niveles; se mantienen resultados pendientes. Véase [alcance y límites](docs/ALCANCE.md).

## Reproducir

Instalar [elan](https://github.com/leanprover/elan) y Git. La versión del compilador se selecciona mediante `lean-toolchain`; las dependencias exactas se fijan en `lake-manifest.json`. No ejecutar `lake update` para reproducir esta versión.

```sh
git clone --branch v0.1.0 https://github.com/lachenmann/tratado-analisis-lean.git
cd tratado-analisis-lean
lean --version
lake exe cache get
lake build
lake env lean TratadoAnalisis/Audit.lean > audit.log
python scripts/check_audit.py audit.log
```

El último comando requiere Python 3. El caché de Mathlib reduce el trabajo de compilación; no sustituye la comprobación del código de este proyecto. El registro histórico de Windows documenta `lake build` con 896 trabajos y caché existente. La etiqueta v0.1.0 superó el CI #1 en Linux: 896 trabajos, 833/833 huellas preservadas, 65 dependencias históricas de Choice, cero sorryAx. [Ejecución verificable](https://github.com/lachenmann/tratado-analisis-lean/actions/runs/45330705764).

Para verificar los bytes de la instantánea inicial en sistemas con GNU coreutils:

```sh
sha256sum -c certificates/TA-LEAN-0010/SHA256SUMS
```

## Organización

- `TratadoAnalisis/Foundations`, `Chapter0`, `Naturals`, `Integers`, `Rationals`: fundamentos y sistemas numéricos.
- `TratadoAnalisis/Dedekind`, `Abstract`, `Chapter7_0010`: cortaduras, cuerpos ordenados, completitud y corolarios.
- `TratadoAnalisis/Audit.lean`: auditoría explícita de declaraciones.
- `certificates/TA-LEAN-0010/`: huellas de la instantánea original y de las consultas axiomáticas.
- `docs/`: correspondencia editorial, metodología, dependencias y límites.

Los certificados de cada versión identifican sus rutas y bytes correspondientes. Los archivos históricos se mantienen, salvo las modificaciones expresamente documentadas. Los archivos auxiliares históricos en la raíz se preservan; el build principal no acredita su reelaboración individual.

## Fundamentos y licencia

Se utiliza `ZFSet` de Mathlib como infraestructura de teoría de conjuntos en Lean. Se distinguen axiomas del metanivel de Lean, hipótesis explícitas de lógica clásica y usos del axioma de elección en la teoría objeto. No se reivindica una formalización enteramente constructiva ni un modelo independiente de la metateoría de Lean.

Código y documentación original de este repositorio: [Apache 2.0](LICENSE). Las dependencias externas conservan sus licencias. El manuscrito y sus ediciones conservan su régimen editorial independiente. Véanse [atribuciones y dependencias](docs/DEPENDENCIAS.md) y [contribuciones](CONTRIBUTING.md).

**Edición de lectura:** [Tratado moderno de Análisis](https://matematicaabierta.cl/libros/otros/tratado-de-analisis.html).
