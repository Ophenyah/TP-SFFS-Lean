/-

Programmation fonctionnelle et preuves sur le code

Dans cette partie, on écrit du code, et on prouve des propriétés sur nos propres fonctions.

Au lieu de faire quelques tests unitaires, on démontrer rigoureusement que le code se comporte comme on veut.


-/


--==========================================================================
-- 1. Ecrire et tester une fonction sur les entiers
--==========================================================================

/-
DEFINIR UNE FONCTION :

`def nom (argument : Type) : TypeResultat := corps`

`Nat` est le type des entiers naturels.
-/

-- Question 1.1 : Ecrire une fonction `double` qui prend en entrée un n : Nat, et retourne  2*n
def double (n : Nat) : Nat := 2*n


-- #eval execute une expression et affiche le résultat dans l'infoview
-- Pour l'appel de fonction : on sépare les paramètres par des espaces.
-- On peut mettre des parenthèses si on garde un espace

#eval double 21


/-
Tester sur une valeur : la tactique `rfl`

`rfl` pour reflexivité prouve une égalité `a=b` en déroulant les définitions et en calculant le plus possible, jusqu'a trouver une egalité
-/

-- Question 1.2 : Prouver que double 16 = 32
theorem exo1_2 : double 16 = 32 :=  by
rfl


/-
Démontrer pour tout n : les tactiques `simp` et `omega`

On veut maintenant démontrer pour tout n, il faut utiliser les deux tactiques suivantes :

- `simp [f]` permet de remplacer la fonction `f` par sa définition
- `omega` permet de prouver le but par les règles de l'arithmétique élémentaire.

Par exemple, omega permet de démontrer que n + 1 = 1 + n, alors que rfl démontre seulement que n + 1 = n + 1

-/

-- Question 1.3 : Prouver que double n = n+n
theorem exo1_3 (n : Nat) : double n = n+n := by
  simp [double]
  omega

--==========================================================================
-- 2. Récurrence sur les listes
--==========================================================================

/-
FONCTIONS RÉCURSIVES ET FILTRAGE

Les listes en Lean4 fonctionnent presque comme les listes d'ocaml.

Une liste de type `List α` est soit :
- `[]`  : la liste vide, aussi appelée `nil` pendant les preuves
- `x::xs` : un élément x de type `α` suivi de la liste xs, aussi appelée `cons x xs` pendant les preuves

On pourra ainsi écrire `[1,2,3]` pour `1::2::3::[]`.

`match` permet de distinguer ces deux cas, `_` désigne une variable qui ne nous sert pas.

`{α  : Type}` signifie que la fonction marche pour tout type d'éléments.
Les accolades indiquent que Lean devine `α` automatiquement.
-/


-- EXEMPLE : tester si une liste est vide
def myIsEmpty {α : Type} (l : List α) : Bool :=
  match l with
  | []     => true
  | _ :: _ => false

#eval myIsEmpty ([] : List Nat)
#eval myIsEmpty [1, 2, 3]


-- Question 2.1 Ecrire la fonction `myLength` qui calcule la taille d'une liste
def myLength {α : Type} (l: List α) : Nat :=
  match l with
  | [] => 0
  | _::t => 1 + myLength t


-- Question 2.2 Ecrire la fonction `myAppend` qui concatène les listes l1 et l2

def myAppend {α : Type} (l1  l2 : List α) : List α :=
  match l1 with
  | [] => l2
  | x::t => x :: myAppend t l2


#eval myAppend [1, 2] [3, 4] -- doit afficher [1, 2, 3, 4]




/-
RECURRENCE SUR LES LISTES: LA TACTIQUE `induction`

La preuve par récurrence suit la même structure que les matchs :

induction l with
    | nil =>
      -- prouver la propriété pour []
      ...
    | cons x xs ih =>
      -- prouver la propriété pour x :: xs,
      -- avec ih : la propriété de récurrence, supposée vraie pour xs
-/

-- On utilisera la tactique `rewrite [h]` qui permet de réécrire le but en remplacant le coté gauche de `h` par son coté droit.


-- Question 2.3 : Prouver que la taille de la concaténation est la somme des tailles.
-- Indication : récurrence sur `l1`. Utilisez `simp` et `rewrite` pour dérouler les définitions et simplifier.
-- Dans le cas `cons`, observer `ih` et le but, puis conclure avec `omega`.
theorem myLength_myAppend {α : Type} (l1 l2 : List α) :
    myLength (myAppend l1 l2) = myLength l1 + myLength l2 := by
  induction l1 with
  | nil =>
    simp [myAppend]
    simp [myLength]
  | cons x xs ih =>
    simp [myLength]
    rewrite [ih]
    omega


-- Question 2.4 : Prouver que concaténer `[]` à droite de `l` ne change pas `l`.
theorem myAppend_nil {α : Type} (l : List α) : myAppend l [] = l := by
  induction l with
  | nil =>
    simp [myAppend]
  | cons x xs ih =>
    simp [myAppend]
    rewrite [ih]
    rfl




/-
Question 2.5 (Expérience) : QUE DÉTECTE UNE PREUVE ?

1. Dans `myAppend`, introduire volontairement un BUG : par exemple, remplacer
   `x :: myAppend xs l2` par `myAppend xs l2` (on oublie `x`).
2. La fonction est-elle encore acceptée ? Qu'affiche le `#eval` ?
3. Vérifiez que les preuves `myLength_myAppend` et `myAppend_nil` ne sont plus valides

À retenir : le typage seul ne détecte pas ce bug. Les théorèmes décrivent le comportement attendu. Une preuve ne garantit que ce que son théorème énonce.

Pour preuve : Dans `myLength`, remplacer dans votre code `_ :: xs => 1 + myLength xs` par `_ :: xs =>myLength xs` (on ne compte plus la longueur). Les preuves restent valides.
-/
