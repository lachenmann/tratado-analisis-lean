# Tomo I · Cotejo de las demostraciones

Los 25 capítulos tienen 830 demostraciones con identificador propio. En cada ficha, el título abre el pasaje del [tratado](https://matematicaabierta.cl/libros/otros/tratado-de-analisis.html) y cada declaración abre las líneas que Lean comprueba. En la [descarga](https://matematicaabierta.cl/libros/otros/tratado-de-analisis-concordancia.zip), el archivo Demostraciones.html muestra el texto de lectura y los términos formales uno al lado del otro.

- [Capítulo 0](C00.md) · 27 demostraciones
- [Capítulo 1](C01.md) · 47 demostraciones
- [Capítulo 2](C02.md) · 21 demostraciones
- [Capítulo 3](C03.md) · 37 demostraciones
- [Capítulo 4](C04.md) · 24 demostraciones
- [Capítulo 5](C05.md) · 9 demostraciones
- [Capítulo 6](C06.md) · 50 demostraciones
- [Capítulo 7](C07.md) · 11 demostraciones
- [Capítulo 8](C08.md) · 17 demostraciones
- [Capítulo 9](C09.md) · 34 demostraciones
- [Capítulo 10](C10.md) · 25 demostraciones
- [Capítulo 11](C11.md) · 20 demostraciones
- [Capítulo 12](C12.md) · 32 demostraciones
- [Capítulo 13](C13.md) · 56 demostraciones
- [Capítulo 14](C14.md) · 53 demostraciones
- [Capítulo 15](C15.md) · 61 demostraciones
- [Capítulo 16](C16.md) · 32 demostraciones
- [Capítulo 17](C17.md) · 32 demostraciones
- [Capítulo 18](C18.md) · 35 demostraciones
- [Capítulo 19](C19.md) · 33 demostraciones
- [Capítulo 20](C20.md) · 32 demostraciones
- [Capítulo 21](C21.md) · 45 demostraciones
- [Capítulo 22](C22.md) · 25 demostraciones
- [Capítulo 23](C23.md) · 33 demostraciones
- [Capítulo 24](C24.md) · 39 demostraciones

## Cómo hacer el cotejo

Conviene empezar por el dominio y los cuantificadores. Si la prueba trata de un cociente, hay que comprobar en qué momento se pasa de un representante a su clase. En las afirmaciones de existencia se distingue entre un testigo para cada dato y una función que reúne todos los testigos. Por último se compara la conclusión, incluidas las cláusulas de unicidad, los casos degenerados y las dos direcciones de una equivalencia. Dos pruebas pueden recurrir a lemas diferentes para establecer el mismo resultado.

Las 2.021 referencias de las fichas corresponden a 1.961 teoremas distintos. Se han excluido las envolturas clásicas y las presentaciones históricas en conjuntos de un tipo fijo cuando se usa ZFSet. Las referencias incluyen lemas de apoyo y resultados intermedios. Hay 55 nombres compartidos por varias demostraciones. El resto del inventario contiene también definiciones, tipos y auxiliares.

### Elección y alcance

Hay 856 teoremas del cotejo cuyo tipo contiene el principio del tercero excluido. Intervienen en 443 fichas. La marca se obtiene examinando la expresión de Lean, con independencia del nombre de la variable ligada. En una ficha con varios lemas, la marca pertenece únicamente a la declaración indicada. La presencia de esa hipótesis en una prueba no establece que el resultado la necesite en toda demostración posible.

En 15.8.9, 16.2.4, 17.2.4 y 18.4.3–5, la elección numerable de reales aparece como hipótesis explícita de la formulación correspondiente. En 18.4.2 se demuestra la dirección que prescinde de esa hipótesis. La comprobación distingue esta condición local del axioma global Classical.choice.

Las 1.230 consultas históricas incluyen 65 dependencias de Classical.choice. Un inventario más amplio de 5.211 nombres encuentra también el lema preexistente de intersección mem_restrictGraph. Para 1.3.2 se coteja la construcción fundacional por separación. Los 1.961 teoremas seleccionados solo usan, como máximo, propext y Quot.sound entre los axiomas del entorno.

## Reproducción

Desde la raíz del proyecto se ejecutan los siguientes comandos con las versiones fijadas.

~~~sh
lake build
python scripts/check_demostraciones.py
~~~

Si se dispone de una copia de la edición web correspondiente, se puede añadir al segundo comando la opción --web seguida de la ruta de su repositorio. Se comprueban las secciones completas tras normalizar los finales de línea y los destinos de las referencias. El directorio certificates/tomo-i contiene la relación de identificadores, las ubicaciones de las declaraciones y las 216 referencias a 64 pasajes complementarios.

El control automático comprueba que cada prueba tiene testigos formales del módulo esperado, que sus tipos y líneas se conservan, que se respetan las restricciones de axiomas y que las seis hipótesis condicionales siguen explícitas. Las huellas fijan la versión que se compara. La revisión del significado de las frases y la suficiencia de los pasos del texto requiere un juicio matemático independiente. El resultado de este programa acredita el cotejo técnico y la validez de las pruebas formales en el entorno fijado.

## Revisión de la prosa

Cada una de las 830 fichas incorpora un dictamen de la revisión matemática asistida por agentes. La comparación abarca las hipótesis, la conclusión y los pasos del argumento. Una ficha puede reunir varias declaraciones, entre ellas lemas auxiliares, casos particulares y otras formulaciones. Las diferencias de método se explican en cada caso.

- **Conforme** · 587 argumentos concuerdan en lo esencial con el desarrollo formal.
- **Alternativa** · 87 argumentos siguen una vía distinta que justifica el resultado.
- **Corregida** · 156 fichas motivaron una corrección o ampliación del texto, incluidas precisiones de notación y de hipótesis.

El lector de la descarga contiene las fichas junto al texto revisado. El archivo dictamenes.tsv permite consultarlas por identificador. Los dictámenes son juicios matemáticos revisables. La verificación del núcleo se aplica exclusivamente a las declaraciones de Lean.
