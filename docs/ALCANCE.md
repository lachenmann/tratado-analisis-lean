# Alcance del desarrollo

El [cotejo del capítulo 9](CIERRE-C09.md) conecta las sucesiones nulas, el cociente, las operaciones, el orden y la incrustación racional con las interfaces conjuntistas. La [auditoría del capítulo 9](../tests/Chapter09Audit.lean) incluye el recíproco seguro sobre nombres racionales. La decidibilidad uniforme de la igualdad y el orden de las clases queda fuera de este resultado. Se mantiene el alcance certificado de cada versión publicada.

El [capítulo 10](CIERRE-C10.md) verifica la completitud secuencial, la propiedad del supremo y la definición 4.8.2 con la misma incrustación racional. La [auditoría](../tests/Chapter10Audit.lean) distingue la construcción independiente del uso posterior de la densidad abstracta. El cálculo de un nombre del límite requiere un aproximador uniforme y un módulo exterior efectivos.

El [capítulo 11](CIERRE-C11.md) compara las dos completaciones por un isomorfismo explícito compatible con las incrustaciones racionales. La [auditoría](../tests/Chapter11Audit.lean) verifica la inversa bilateral y su fórmula por sucesiones de frontera. La construcción usa tercero excluido explícito y evita la elección numerable. Quedan fuera de este alcance la conversión computable de presentaciones arbitrarias y la unicidad general de completaciones.

El [capítulo 12](CIERRE-C12.md) demuestra la unicidad general sobre ℚ mediante el transporte por trazas y supremos. Toda completación tiene la incrustación racional canónica, cuya imagen es el subcuerpo primo. La [auditoría](../tests/Chapter12Audit.lean) verifica que el teorema abstracto es independiente de los dos modelos y que el corolario 12.8.3 recupera el isomorfismo del capítulo 11. La unicidad es extensional. La conversión efectiva entre presentaciones queda fuera de su alcance.

El [capítulo 13](CIERRE-C13.md) abre la Parte II sobre un cuerpo ordenado completo arbitrario. Prueba el criterio de Cauchy por envolventes de colas, Bolzano–Weierstrass por bisección recurrente y la caracterización de los límites extremos como mínimo y máximo de los puntos límite. Los límites extremos se definen para sucesiones acotadas. El selector de visitas se determina por mínimos sucesivos y la bisección usa tercero excluido explícito. La [auditoría](../tests/Chapter13Audit.lean) controla estas dependencias. La construcción no garantiza una extracción computable para sucesiones arbitrarias.

El [capítulo 14](CIERRE-C14.md) estudia las series mediante sus sumas parciales. Construye las raíces de índice positivo por supremo y demuestra los criterios de convergencia, el control del resto de Leibniz y la invariancia bajo reordenamientos absolutamente convergentes. El criterio de razón exige términos eventualmente no nulos y la versión del criterio de la raíz con límite superior finito exige raíces acotadas. La [auditoría](../tests/Chapter14Audit.lean) incluye ejemplos de frontera y el cambio de suma de una serie condicional por una permutación explícita.

El [capítulo 15](CIERRE-C15.md) construye la topología de la recta sobre el portador del cuerpo ordenado. La clausura y la clausura secuencial coinciden para abiertos y para partes de conjuntos enumerados. El teorema general de §15.8.9 recibe la elección numerable de reales como hipótesis. La [auditoría](../tests/Chapter15Audit.lean) comprueba los grafos sobre el conjunto potencia, los contraejemplos a igualdades de operaciones y la no enumerabilidad de la recta mediante tercios encajados.

El [capítulo 16](CIERRE-C16.md) exige acumulación en los límites en un punto y falta de cota en la dirección de aproximación en infinito. La recíproca del criterio secuencial se demuestra por mínimos para dominios enumerados y con elección numerable explícita en el caso general. La [auditoría](../tests/Chapter16Audit.lean) comprueba los dominios del cociente y la composición, la reconstrucción por los lados que acumulan y los límites del recíproco en ambas semirrectas.

El [capítulo 17](CIERRE-C17.md) caracteriza la continuidad relativa, incluidos los puntos aislados y el dominio vacío. La elección numerable de reales interviene como hipótesis explícita en el criterio secuencial universal. Se prueban la continuidad de polinomios, racionales y radicales y las reglas de continuidad uniforme con sus cotas. La [auditoría](../tests/Chapter17Audit.lean) incluye el caso de un cociente cuyo dominio excluye un punto aun después de cancelar un factor. La compacidad y el teorema de Heine–Cantor corresponden al capítulo 18.

El [capítulo 18](CIERRE-C18.md) desarrolla compacidad por cubiertas, Heine–Borel, extremos, uniformidad en compactos, conexidad y valor intermedio. La [auditoría](../tests/Chapter18Audit.lean) delimita el uso de la elección numerable en el recíproco del criterio secuencial. La imagen de un intervalo cerrado no vacío se describe sobre el triple de la función.

# Alcance vigente v0.2.0 — certificado

Véase [C08](TA-LEAN-0011-C08.md) y la [CI #19 de main](https://github.com/lachenmann/tratado-analisis-lean/actions/runs/45512352728), PASS. El núcleo conjuntista de §§8.1–8.7 está certificado; la efectividad, el cotejo literal de las variantes de prueba y la construcción del cuerpo de Cauchy no quedan acreditados por este corte. El capítulo 9 es el objetivo previsto de v0.3.0. Se preservan los pendientes históricos y `lakefile.toml` por identidad certificada. A continuación, alcance histórico de cada versión.

# Alcance y límites de v0.1.0

Base: TA-LEAN-0010, cierre canónico del 24-11-2026. Se exportan las 142 fuentes Lean y tres configuraciones certificadas, sin reescribir las demostraciones, junto con la referencia de 833 huellas de auditoría. La instantánea original de fuentes y configuración tiene 1.046.594 bytes.

## Niveles de certificación

- `lean-check`: contraste de resultados con estructuras estándar; no equivale por sí mismo a un cotejo fundacional con el manuscrito.
- `lean-structural`: desarrollo en estructuras propias del lenguaje de tipos.
- `lean-foundational-bridge`: puente hacia la infraestructura conjuntista.
- `lean-foundational`: representación de los objetos conjuntistas del tratado y sus operaciones.

Una declaración elaborada no equivale necesariamente a una demostración humana traducida paso a paso. En particular, TA-THM-00057 y TA-COR-00028 tienen una prueba formal alternativa de Pell. Véase [correspondencia](CORRESPONDENCIA.md).

## Dependencias axiomáticas

| Huella | Consultas |
|---|---:|
| `propext, Quot.sound` | 757 |
| `Classical.choice, propext, Quot.sound` | 65 |
| `Quot.sound` | 4 |
| `propext` | 3 |
| Sin axiomas | 4 |
| Total | 833 |

Las 71 consultas incorporadas en TA-LEAN-0010 no añaden dependencias de `Classical.choice`. Cero `sorryAx` entre las consultas auditadas. El tercero excluido, cuando se necesita en los nuevos resultados, se suministra explícitamente como `em : ∀ p : Prop, p ∨ ¬p`. Esto no certifica constructividad integral. Las definiciones auxiliares `N05A1.pellPair` y `QuadraticCofinality0010` están elaboradas y consultadas mediante `#check`, pero no poseen consulta axiomática individual en esa auditoría.

## Trabajo pendiente

- Cotejo semántico de la capa `lean-check` del capítulo 0 y formalización pendiente de TA-PRO-00427, TA-PRO-00428 y TA-COR-00139.
- Interfaz exclusivamente de grafo de las incrustaciones.
- Unicidad e isomorfismos de completaciones y puente hacia `ℝ` de Mathlib.
- Sucesiones racionales, construcción de Cauchy y desarrollo posterior del análisis.

El alcance no se extiende a esos resultados por publicar esta versión.

## Evidencia

La compilación histórica I03 de Windows (Lean 4.32.1) tuvo 896 trabajos con caché existente y se cotejó independientemente con las fuentes exportadas. El cierre posterior fue documental: no ejecutó un nuevo kernel. La referencia de axiomas de esta edición se conserva en `certificates/TA-LEAN-0010/AXIOMAS.txt`. Los logs internos, identificadores de almacenamiento y respaldos privados no se incluyen.

## Consolidación v0.1.1

Se conserva la instantánea histórica de v0.1.0 y su auditoría de 833 declaraciones. El CI #1 de aquella etiqueta concluyó satisfactoriamente en Linux el 24-11-2026 (896 trabajos; 833 huellas; 65 Choice históricas; cero sorryAx), con caché de Mathlib. La consolidación limpia comentarios y diagnósticos de N05 y añade interfaces públicas por alias y un puente definicional de positividad. La auditoría separada comprueba 25 declaraciones nuevas (24 aliases y el puente); no se presentan como 25 resultados matemáticos nuevos. Los dos auxiliares de N05 antes consultados mediante #check siguen consultándose en tests/PublicAPI.lean. El certificado de la versión está en certificates/v0.1.1. No se amplía el alcance matemático del tratado en esta versión.

El siguiente bloque, v0.1.2, preparará los prerrequisitos de Cauchy: TA-THM-00035, TA-THM-00038/00039, TA-PRO-00077 y las leyes naturales TA-THM-00016–00022, TA-PRO-00170 y el cotejo de TA-PRO-00069. El núcleo de sucesiones racionales quedó certificado en v0.2.0; la construcción del cuerpo de Cauchy se reserva al capítulo 9.

## Prerrequisitos de v0.1.2

Se incorporan los 18 nodos documentados en la correspondencia. Los CI #8–#11 certifican los cuatro bloques. La auditoría acumulada contiene 952 consultas (833 históricas, 25 de API y 94 de los nuevos tramos), 65 dependencias de Choice históricas y ninguna dependencia de sorryAx. TA-PRO-00428 deja de figurar como pendiente en este corte. Las equivalencias positivas de completitud no exigen em, mientras las formulaciones editoriales por no vaciedad negativa lo reciben explícitamente. La efectividad de TA-PRO-00170 se acredita para códigos Nat suministrados, sin extracción global desde ZFSet.

El alcance no equivale a cerrar todos los nodos de los capítulos 0–7. Permanecen pendientes, entre otros, el cotejo semántico del capítulo 0, TA-PRO-00427, TA-COR-00139, TA-COR-00010, TA-COR-00014, las interfaces de incrustación exclusivamente por grafo y los isomorfismos de completaciones. El siguiente objetivo de aquel corte fue el capítulo 8: sucesiones racionales y aproximación, ya incorporado en v0.2.0. No se modifica el manuscrito canónico mediante esta integración.
