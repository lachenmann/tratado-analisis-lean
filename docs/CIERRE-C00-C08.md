# Cotejo de los capítulos 0–8

El cierre se registra por resultado del manuscrito y no por el último
capítulo alcanzado en Lean. Para cada enunciado se debe distinguir la
realización conjuntista, el control en tipos estándar, el resultado
lógicamente más débil y la prueba alternativa del mismo enunciado.
Las convenciones o notas sin contenido proposicional no se cuentan
como teoremas pendientes. El cotejo no cambia la release v0.2.0.

| Tramo | Evidencia inicial | Cotejo que resta |
|---|---|---|
| §0.1 | `ZFSet` es la infraestructura usada por el desarrollo | Distinguir los principios suministrados por la infraestructura de las declaraciones que el tratado deriva a partir de ellos. |
| §§0.2–3 | `Chapter0.ElementarySets`; `Chapter0.SubsetChecks` y `Chapter0.EmptyChecks` son controles históricos | Cotejar las convenciones restantes y constatar la verificación del módulo nuevo antes de dar el bloque por cerrado. |
| §§0.4–6 | PR #28–31 y módulos previos de `Foundations` para triples, espacios de funciones y cocientes | Conciliar toda la sección con [CORRESPONDENCIA](CORRESPONDENCIA.md), sin inferir cobertura de los ítems que no se mapearon. |
| §0.7 | `Chapter0.SetOrders` formaliza las definiciones y unicidades sobre portadores ordenados arbitrarios | El resultado de tricotomía recibe explícitamente los dos casos de igualdad. Verificar la auditoría del módulo sin depender de cuerpos o cortaduras. |
| Capítulos 1–7 | [Correspondencias y prerrequisitos](CORRESPONDENCIA.md), PR #22–27 y cadena de Dedekind hasta la raíz de dos | Contrastar las firmas y el nivel de formalización sección por sección. Revisar en particular las interfaces de incrustación exclusivamente por grafo mencionadas en [ALCANCE](ALCANCE.md). |
| Capítulo 8 | [Corte conjuntista C08](TA-LEAN-0011-C08.md) y verificación acumulativa de la incompletitud secuencial | Demostrar la efectividad en códigos de la bisección y su acuerdo con el grafo existente. Registrar por separado el cotejo literal de las variantes de prueba y toda afirmación adicional de computabilidad. |

Una etapa se puede dar por cerrada cuando el cotejo identifica las
declaraciones correspondientes, las pruebas nuevas pasan en Lean y el
verificador confirma la regresión histórica. Los capítulos 9–10 ya
integrados se conservan como están. El capítulo 11 no es parte de esta
campaña.
