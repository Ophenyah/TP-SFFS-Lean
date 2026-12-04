/-
Logique et prise en main des tactiques

Dans cette partie, on démontre des propriétés simples sur la logique des propositions.
-/

/-
Étant donné un théorème, on veut en fournir une preuve à l'aide de TACTIQUES : des instructions qui construisent la preuve étape par étape.

À chaque étape, l'InfoView affiche :
- les HYPOTHÈSES : ce dont on dispose (au-dessus de `⊢`) ;
- le BUT (goal)  : ce qu'il reste à démontrer (après `⊢`).

La notation `hA : A` se lit « hA est une preuve de A ».
`A` est la proposition, `hA` est le nom donné à sa preuve.
-/



section LogiquePropositionnelle

variable (P Q R : Prop)



--==========================================================================
-- 1. Implication
--==========================================================================



/-
PREMIÈRE TACTIQUE : `exact`

Si le but est `A` et que l'on dispose d'une hypothèse `hA : A`, on possède exactement la preuve demandée.
La tactique `exact hA` permet alors de conclure.
-/

-- Question 1.1 En supposant que l'on a une preuve hp de P, démontrer P
theorem ex1_1 (hp : P) : P := by
  exact hp


/-
SECONDE TACTIQUE : `intro`

Pour démontrer une implication `A → B`, on suppose que l'on a une preuve de A, puis sous cette hypothèse, on démontre B.

C'est exactement ce que fait la tactique `intro` :
Si l'on a un but `A → B`, alors `intro h` :
- Ajoute `h : A` aux hypothèses (On suppose que l'on a une preuve `h` de `A`)
- Remplace le but par `B`

On peut choisir le nom qu'on veut pour h.
-/

-- Question 1.2 Démontrer que P implique P
theorem ex1_2 : P → P := by
  intro hP
  exact hP



-- Question 1.3 Démontrer que si P est vrai, alors Q implique P
theorem ex1_3 : P → (Q → P) := by
  intro hP
  intro _hQ
  exact hP


/-
TROISIEME TACTIQUE : `apply`

Supposons que le but soit `B`, et que l'on dispose d'une hypothèse `hAB : A → B`, c'est-à-dire "si A alors B". De façon intuitive, pour démontrer B, il suffit de démontrer A puis d'appliquer h pour transformer la preuve obtenue.

C'est ce que nous permet de faire la tactique `apply`, `apply hAB` remplace le but `B` par le nouveau but `A`.


C'est le même raisonnement mais "a l'envers", on part de ce qu'on veut démontrer,  et on cherche ce qu'il suffit de prouver pour le démontrer.
-/


-- Question 1.4 Démontrer le modus ponens
theorem ex1_4 : P → (P → Q) → Q := by
  intro hP
  intro hPQ
  apply hPQ
  exact hP



-- Question 1.5 Demontrer la transitivité de l'implication
theorem ex1_5 : (P → Q) → (Q → R) → (P → R) := by
  intro hPQ
  intro hQR
  intro hP
  apply hQR
  apply hPQ
  exact hP



--==========================================================================
-- 2. La conjonction "ET"
--==========================================================================


/-

PROUVER UN `ET` : `constructor`

(`∧` s'écrit avec `"\and"`)

Pour démontrer `A ∧ B`, il faut fournir une preuve de `A` ET une preuve de `B`. Pour cela, il faut utiliser la tactique `constructor`, qui transforme le but `A ∧ B` en deux buts `A` et `B`.

SEPARER LES BUTS : `·`

Chaque `·` (\.) ouvre la preuve d'un des buts, les lignes qui appartiennent à ce but sont indentés sous le point

UTILISER UNE PREUVE DE `ET` : `.right` et `.left`

Si l'on dispose de `h: A ∧ B`, alors :
- `h.left` est une preuve de `A`
- `h.right` est une preuve de `B`

On pourra ainsi par exemple faire `exact h.left`
-/


-- Pour comprendre cet exemple, n'hésitez pas a vous balader dedans, et à regarder comment la fenetre infoview évolue
example : P → Q → (P ∧ Q) := by
  intro hP
  intro hQ
  constructor
  · exact hP
  · exact hQ



-- Question 2.1 Démontrer que `P ∧ Q` implique `P`
theorem ex2_1 : (P ∧ Q) → P := by
  intro hPQ
  exact hPQ.left



-- Question 2.2 Démontrer que le ET est commutatif
theorem ex2_2 : (P ∧ Q) → (Q ∧ P):= by
  intro hPQ
  constructor
  · exact hPQ.right
  · exact hPQ.left



--==========================================================================
-- 3. La disjonction "OU"
--==========================================================================



/-
PROUVER UN `OU` : les tactiques `left` and `right`

(`∨` s'écrit avec `"\or"`)


Pour démontrer `A ∨  B`, il faut fournir une preuve de `A` OU une preuve de `B`. Pour cela, il faut choisir quel coté on veut démontrer, et utiliser ainsi la tactique `left` ou `right`, qui transforme le but `A ∨  B` en un but :  `A` ou `B` selon le coté choisi.


UTILISER UNE PREUVE DE `OU` : `cases`

Si l'on dispose de `h: A ∨ B`, on sait que A ou B est vrai, sans savoir lequel. Il faut donc démontrer dans les DEUX cas, via la tactique cases

cases h with
    | inl hA =>
      -- premier cas : on dispose de hA : A
      ...
    | inr hB =>
      -- second cas : on dispose de hB : B


`inl` désigne le cas de gauche et `inr` le cas de droite.
Les noms `hA` et `hB` sont libres. Remplacez chaque `...` par une preuve.
-/


-- Un exemple pour voir a quoi ressemble une preuve par cases. Trivial avec un intro/exact, mais pour l'exemple on va faire avec cases
-- Etudiez le lean infoview pendant que vous parcourez le théoreme
example : (P ∨ Q) → (P ∨  Q) := by
  intro hPQ
  cases hPQ with
  | inl hP =>
    left
    exact hP
  | inr hQ =>
    right
    exact hQ



-- Question 3.1 : Démontrer que si P est vrai, alors (P ∨ Q) est vrai.
theorem ex3_1 : P → (P ∨ Q) := by
  intro hP
  left
  exact hP

-- Question 3.2 : Démontrer que "OU" est commutatif (P ∨ Q → Q ∨ P).
theorem ex3_2 : (P ∨ Q) → (Q ∨ P) := by
  intro hPorQ
  cases hPorQ with
  | inl hP => right
              exact hP
  | inr hQ => left
              exact hQ

--==========================================================================
-- 4. La négation `¬` et la contradiction `False`
-- Partie un peu bonus, si vous y arrivez pas vous pouvez passer à la suite.
--==========================================================================

/-
LA PROPOSITION FAUSSE : `False`

`False` est une proposition qui n'a AUCUNE preuve.
Si les hypothèses permettent d'obtenir une preuve de `False`, c'est qu'elles sont contradictoires. On peut alors en déduire n'importe quoi.

LA NÉGATION : `¬P`

`\neg` pour ¬

En Lean, `¬P` est défini comme `P → False` :
"si l'on avait une preuve de P, on obtiendrait une contradiction".

Une négation est donc une IMPLICATION. On réutilise `intro` et `apply` :

1. PROUVER une négation : si le but est `¬P`, `intro hP` suppose P.
2. UTILISER une négation : si l'on a `hnP : ¬P` et que le but est
   `False`, `apply hnP` demande de prouver P.



LA TACTIQUE `contradiction`

Elle termine la preuve, quel que soit le but, si elle trouve une contradiction dans les hypothèses, par exemple `hP : P` et `hnP : ¬P`.
Elle ne construit pas à notre place une contradiction qui demanderait d'abord d'enchaîner des implications.
-/


-- Question 4.1 : Démontrer que P et ¬P ne peuvent pas être vraies simultanément
-- Deux stratégies possibles : utiliser "apply" ou "contradiction"
theorem ex4_1 : P → ¬P → False := by
  intro hP
  intro hnP
  apply hnP
  exact hP

theorem ex4_1_bis : P → ¬P → False := by
  intro hP
  intro hnP
  contradiction



-- Question 4.2 ; Démontrer la formule de la contraposée
theorem ex4_2 : (P → Q) → ¬Q → ¬P := by
  intro hPQ
  intro hnQ
  intro hP
  apply hnQ
  apply hPQ
  exact hP


-- Question 4.3 : Démontrer que si P est vraie, alors il est impossible que non-P soit vraie
theorem ex4_3 : P → ¬¬P := by
  intro hP
  intro hnP
  contradiction -- ou des applys


-- Question 4.4 : Démontrer la 1ere implication de De Morgan
theorem ex4_4 :  (¬P ∨ ¬Q ) → ¬(P ∧ Q) := by
  intro hnPonQ
  intro hPQ
  cases hnPonQ with
  | inl hnP => apply hnP
               exact hPQ.left
  | inr hnQ => apply hnQ
               exact hPQ.right




end LogiquePropositionnelle
