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
| Capítulo 7 | [Correspondencias y prerrequisitos](CORRESPONDENCIA.md), PR #22–27 y cadena de Dedekind hasta la raíz de dos | Contrastar las firmas y el nivel de formalización sección por sección. Revisar en particular las interfaces de incrustación exclusivamente por grafo mencionadas en [ALCANCE](ALCANCE.md). |
| Capítulo 8 | [Corte conjuntista C08](TA-LEAN-0011-C08.md) y verificación acumulativa de la incompletitud secuencial | Demostrar la efectividad en códigos de la bisección y su acuerdo con el grafo existente. Registrar por separado el cotejo literal de las variantes de prueba y toda afirmación adicional de computabilidad. |

Una etapa se puede dar por cerrada cuando el cotejo identifica las
declaraciones correspondientes, las pruebas nuevas pasan en Lean y el
verificador confirma la regresión histórica. Los capítulos 9–10 ya
integrados se conservan como están. El capítulo 11 no es parte de esta
campaña.
