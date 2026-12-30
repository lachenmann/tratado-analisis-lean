# Cotejo de los capítulos 0–8

El cierre se registra por resultado del manuscrito y no por el último
capítulo alcanzado en Lean. Para cada enunciado se debe distinguir la
realización conjuntista, el control en tipos estándar, el resultado
lógicamente más débil y la prueba alternativa del mismo enunciado.
Las convenciones o notas sin contenido proposicional no se cuentan
como teoremas pendientes. El cotejo no cambia la release v0.2.0.

| Tramo | Evidencia inicial | Cotejo que resta |
|---|---|---|
| Capítulo 0 | [Inventario de supuestos y cierre del cotejo](CIERRE-C00.md), con [tabla del §0.6](COTEJO-C00-S06.md) | Los enunciados de la edición pública están cotejados. Una formalización sintáctica de ZF o un evaluador ejecutable no se consideran parte de este cierre. |
| Capítulo 1 | [Cotejo de los naturales](CIERRE-C01.md) y [auditoría](../tests/Chapter01Audit.lean) | Enunciados de la edición pública cotejados. No se reorganiza la cadena histórica de imports. |
| Capítulo 2 | [Cotejo de los enteros](CIERRE-C02.md) y [auditoría](../tests/Chapter02Audit.lean) | Enunciados de la edición pública cotejados, con la incrustación, la sustracción, la forma normal y los criterios sobre los grafos canónicos. |
| Capítulo 3 | [Cotejo de los racionales](CIERRE-C03.md) y [auditoría](../tests/Chapter03Audit.lean) | Las 64 entradas numeradas de la edición pública están cotejadas, incluidas las incrustaciones canónicas, la aritmética y el orden. |
| Capítulo 4 | [Cotejo de cuerpos ordenados y completitud](CIERRE-C04.md) y [auditoría](../tests/Chapter04Audit.lean) | Las 36 entradas numeradas de la edición pública están cotejadas, incluidas las cuatro formulaciones de completitud y la densidad de la imagen racional de una completación. |
| Capítulo 5 | [Cotejo de las cortaduras de Dedekind](CIERRE-C05.md) y [auditoría](../tests/Chapter05Audit.lean) | Las 15 entradas numeradas están cotejadas, incluida la decisión de pertenencia a α₂ sobre nombres racionales y la inclusión propia de la imagen de ℚ. |
| Capítulo 6 | [Cotejo de la aritmética de las cortaduras](CIERRE-C06.md) y [auditoría](../tests/Chapter06Audit.lean) | Las 68 entradas y el control fundacional están cotejados. Las operaciones y la incrustación usan los triples canónicos, sin recurrir a la completitud de Dedekind. |
| Capítulo 7 | [Cotejo de la completitud de Dedekind](CIERRE-C07.md) y [auditoría](../tests/Chapter07Audit.lean) | Las 12 entradas numeradas y la función conjuntista del supremo están cotejadas. La completación y su imagen densa usan la incrustación canónica, y el cuadrado de α₂ usa el producto de Dedekind. |
| Capítulo 8 | [Cotejo de sucesiones racionales y aproximación](CIERRE-C08.md) y [auditoría](../tests/Chapter08Audit.lean) | Los 27 resultados y la entrada de notación están cotejados. Se verifican la bisección sobre códigos, su acuerdo con los grafos certificados y el primer índice de anchura como módulo de Cauchy. |

Una etapa se puede dar por cerrada cuando el cotejo identifica las
declaraciones correspondientes, las pruebas nuevas pasan en Lean y el
verificador confirma la regresión histórica. El [cotejo del capítulo 9](CIERRE-C09.md)
y su [auditoría](../tests/Chapter09Audit.lean) se documentan por separado.
El [cotejo del capítulo 10](CIERRE-C10.md) y su [auditoría](../tests/Chapter10Audit.lean)
cubren las 36 entradas sobre completitud del cuerpo de Cauchy.
El [cotejo del capítulo 11](CIERRE-C11.md) y su [auditoría](../tests/Chapter11Audit.lean)
cubren las 27 entradas sobre el isomorfismo entre Cauchy y Dedekind,
su compatibilidad con ℚ y la fórmula de la inversa.
El [cotejo del capítulo 12](CIERRE-C12.md) y su [auditoría](../tests/Chapter12Audit.lean)
cubren las 38 entradas sobre la copia racional canónica, el transporte por trazas
y la unicidad de la completación ordenada sobre ℚ.
El [cotejo del capítulo 13](CIERRE-C13.md) y su [auditoría](../tests/Chapter13Audit.lean)
cubren las 76 entradas iniciales de la Parte II, desde las sucesiones reales
hasta la caracterización de los límites inferior y superior.
El [cotejo del capítulo 14](CIERRE-C14.md) y su [auditoría](../tests/Chapter14Audit.lean)
cubren las 66 entradas sobre series numéricas, desde las sumas parciales
hasta el criterio de la raíz con límite superior finito.
El [cotejo del capítulo 15](CIERRE-C15.md) y su [auditoría](../tests/Chapter15Audit.lean)
cubren las 79 entradas sobre topología de la recta, incluida la distinción
entre clausura y clausura secuencial.
El [cotejo del capítulo 16](CIERRE-C16.md) y su [auditoría](../tests/Chapter16Audit.lean)
cubren las 40 entradas sobre límites de funciones, desde la aproximación
perforada hasta los límites del recíproco en las dos semirrectas.
El [cotejo del capítulo 17](CIERRE-C17.md) y su [auditoría](../tests/Chapter17Audit.lean)
cubren las 36 entradas sobre continuidad relativa y uniforme, incluidos
los criterios secuenciales y las funciones elementales.
El [cotejo del capítulo 18](CIERRE-C18.md) y su [auditoría](../tests/Chapter18Audit.lean)
cubren las 41 entradas de compacidad y conexidad, incluidas las hipótesis
del criterio secuencial y la descripción exacta del recorrido.

El [índice de correspondencias](CORRESPONDENCIA.md) continúa con los capítulos
[19](CIERRE-C19.md), [20](CIERRE-C20.md), [21](CIERRE-C21.md), [22](CIERRE-C22.md),
[23](CIERRE-C23.md) y [24](CIERRE-C24.md). Las 251 entradas de ese tramo llegan
hasta el ejemplo de una función suave cuya serie de Taylor no la representa.
