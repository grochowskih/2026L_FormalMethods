# Metody formalne i weryfikacja protokołów kryptograficznych
Materiały do zajęć z przedmiotu *Metody formalne i weryfikacja protokołów kryptograficznych*. 

Przedmiot prowadzony jest na Wydziale Matematyki i Nauk Informacyjnych Politechniki Warszawskiej, na studiach magisterskich, na kierunku Matematyka (specjalność: Matematyka w cyberbezpieczeństwie), w semestrze letnim 2025/2026.

W ramach przedmiotu prowadzone są:
- wykład, czwartki, 14:15 - 16:00, sala 431 (gmach MiNI PW) [@grochowskih](https://github.com/grochowskih),
- laboratoria, czwartki, 18:15 - 20:00, sala 218 (gmach MiNI PW) [@grochowskih](https://github.com/grochowskih).

## Terminy kolokwiów
- Kolokwium 1: 16.04.2026 (Ósme zajęcia - Lab), 18:15.
- Kolokwium 2: 11.06.2026 (Piętnaste zajęcia - Lab), 18:15.

## Kalendarz

<table><thead>
  <tr>
    <th>Data</th>
    <th>Rodzaj</th>
    <th>Temat</th>
  </tr></thead>
<tbody>
  <tr>
    <td rowspan="1">25.02</td>
    <td>Wykład</td>
    <td>Czym są metody formalne? Po co? Czego będziemy się uczyć?</td>
  </tr>
  <tr>
    <td rowspan="2">04.03 (<b>Środa</b>)</td>
    <td>Wykład (<b>8:15, 329</b>)</td>
    <td>Wprowadzenie do teorii typów i składni Rocq.</td>
  </tr>
  <tr>
    <td>Laby (<b>14:15, 217</b>)</td>
    <td>Zapoznanie ze składnią Rocq. Definicje podstawowych typów i funkcji. Ewaluacja wyrażeń. Sprawdzanie typów.</td>
  </tr>
  <tr>
    <td rowspan="2">12.03</td>
    <td>Wykład</td>
    <td>Wprowadzenie do dowodzenia w Rocq. Język taktyk LTac. Cele z wiedzą, stany oraz etykietowane systemy przejść.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Wprowadzenie do dowodów w Rocq i podstawowe taktyki.</td>
  </tr>
  <tr>
    <td rowspan="2">19.03</td>
    <td>Wykład</td>
    <td>Wprowadzenie do dowodów indukcyjnych dla liczb naturalnych. Przejście w LTS opate o taktykę induction. Taktyka assert.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Dowody indukcyjne dla liczb naturalnych. Przykłady zastosowań taktyki assert. Przypomnienie z definiowania funkcji rekurencyjnych.</td>
  </tr>
  <tr>
    <td rowspan="2">26.03</td>
    <td>Wykład</td>
    <td>Typy indukcyjne, typ listowy, struktury drzewiaste. Typy modelujące liczby rzeczywiste. Idea przekrojów Dedekinda.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Dowody indukcyjne dla typu listowego, definiowanie typów modelujących drzewa.</td>
  </tr>
  <tr>
    <td rowspan="2">02.04</td>
    <td>Wykład</td>
    <td>Typy produktowe i sumy rozłącznej. Modelowanie spójników logicznych. Taktyki split, left, right, exists.</td>
  </tr>
  <tr>
    <td>Laby (08.04)</td>
    <td>Dowody z alternatywą i koniunkcją.</td>
  </tr>
  <tr>
    <td rowspan="2">09.04</td>
    <td>Wykład</td>
    <td>Sposoby modelowania relacji. Modelowanie relacji przy pomocy typów i konstruktorów.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Relacje równoważności.</td>
  </tr>
  <tr>
    <td rowspan="2">16.04</td>
    <td>Wykład</td>
    <td>Omówienie zasad projektu. Rekurencja ogonowa.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Kolokwium.</td>
  </tr>
  <tr>
    <td rowspan="2">23.04</td>
    <td>Wykład</td>
    <td>Omówienie kolokwium. Wprowadzenie do problemu SAT. Postać CNF i transformacja do niej. Problemy 3-SAT i 2-SAT.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>GIT.</td>
  </tr>
  <tr>
    <td rowspan="2">30.04</td>
    <td>Wykład</td>
    <td>Algorytmy do problemu SAT. Algorytm APT dla 2-SAT. Wnioskowanie klauzul. Propagacja jednostkowa.</td>
  </tr>
  <tr>
    <td>Laby (<b>29.04</b>)</td>
    <td>Transformacja do postaci CNF. Wartościowania. Format dimacs.</td>
  </tr>
  <tr>
    <td rowspan="2">07.05</td>
    <td>Wykład</td>
    <td>Algorytm CDCL. Modelowanie problemów kombinatorycznych. Kolorowania grafów.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Modelowanie problemów kombinatorycznych.</td>
  </tr>
  <tr>
    <td rowspan="2">14.05</td>
    <td>Wykład (<b>45 min</b>)</td>
    <td>Wybrane SAT-Solvery - Glucose, CaDiCal. Przekazanie wejścia w formacie dimacs. Interpretacja wyjścia. Druga godzina: Godziny Rektorskie.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Godziny Rektorskie.</td>
  </tr>
  <tr>
    <td rowspan="2">21.05</td>
    <td>Wykład</td>
    <td>Niespełnialność formuł logicznych. Generowanie dowodów niespełnialności. Rezolucje. Dowody klauzulowe i rezolucyjne. Weryfikacja dowodów, drat-trim.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Python: Zapoznanie z wbudowanymi bibliotekami do analizy formuł logicznych i wbudowanymi SAT-Solverami. Możliwości, funkcjonalności, problemy.</td>
  </tr>
  <tr>
    <td rowspan="2">28.05</td>
    <td>Wykład</td>
    <td>Prezentacje projektów (23.06)</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Konsultacje implementacji wykonanej na potrzeby projektu zaliczeniowego.</td>
  </tr>
  <tr>
    <td rowspan="2">11.06</td>
    <td>Wykład</td>
    <td>Szczegółowe wykorzystanie metod formalnych do weryfikacji protokołów kryptograficznych. Język choreografii. Applied Pi-Calculus - podstawy. System Proverif.</td>
  </tr>
  <tr>
    <td>Laby</td>
    <td>Kolokwium.</td>
  </tr>
</tbody></table>

## Sposób oceny 

Szczegłowy regulamin dostępny jest na stronie przedmiotu w USOS. Do uzyskania łącznie jest 100 punktów w następujący sposób:
- Kolokwium 1 (30 punktów),
- Kolokwium 2 (30 punktów), 
- Projekt (40 punktów),
- Aktywność (10 punktów).

Końcowy wynik punktowy to suma uzyskanych punktów (przy czym, jeśli przekracza 100 punktów, to jest ona równa 100 punktom).

Warunkami koniecznymi uzyskania zaliczenia są:
- uzyskanie co najmniej 15 punktów z projektu,
- uzyskanie sumarycznie z obu kolokwiów co najmniej 25 punktów,
- uzyskanie łącznie więcej niż 50 punktów z przedmiotu.

<table><thead>
  <tr>
    <th>Przedział punktów</th>
    <th>Ocena</th>
  </tr></thead>
<tbody>
  <tr>
    <td>[0, 50]</td>
    <td>2.0</td>
  </tr>
  <tr>
    <td>[51, 60]</td>
    <td>3.0</td>
  </tr>
  <tr>
    <td>[61, 70]</td>
    <td>3.5</td>
  </tr>
  <tr>
    <td>[71, 80]</td>
    <td>4.0</td>
  </tr>
  <tr>
    <td>[81, 90]</td>
    <td>4.5</td>
  </tr>
  <tr>
    <td>[91, 100]</td>
    <td>5.0</td>
  </tr>
</tbody></table>

