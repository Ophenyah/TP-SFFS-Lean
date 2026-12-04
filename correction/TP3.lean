/-

Fortement inspiré du Hutton's razor et de Correctness of a Compiler for Arithmetic Expressions, 1967


Vérification d'un programme - Mini-Compilateur Boss final

Dans cette dernière partie, il va falloir coder et démontrer qu'un compilateur est correct.

On dit qu'un compilateur est correct si le programme compilé conserve le comportement du programme original.

On considèrera pour la suite :

- Le langage source : Des expressions arithmétiques avec constantes et additions
- le langage cible : du bytecode pour une machine a pile simple (PUSH et ADD)
- le théorème final : Pour toute expression `e`, compiler `e` puis l'executer donne le même résultat que juste executer `e`



Plusieurs fonctions sont déjà fournies, prenez le temps de bien les comprendre.
Si vous êtes bloqués, essayez des `simp`, `rewrite` ou des `rfl`, ca peut bien avancer le probleme

-/



-- ==========================================================================
-- ÉTAPE 1 : Le langage source (Arbre de syntaxe abstraite & Évaluateur)
-- ==========================================================================



/-
LES TYPES INDUCTIFS

`inductive` définit un type en donnant toutes les façons de construire ses valeurs : ses CONSTRUCTEURS. Une `Expr` est soit :
- `Expr.const n`   : une constante ;
- `Expr.add e1 e2` : l'addition de deux expressions plus petites.

Une expression est donc un ARBRE. L'expression `(2 + 3) + 5` est de la forme :

              add
             /   \
           add    const 5
          /   \
    const 2   const 3

`Expr.add` ne calcule rien : il représente uniquement la syntaxe.

C'est la fonction d'évaluation `eval` qui donne un sens (une valeur) à cet arbre en effectuant le calcul.

`deriving Repr` permet à Lean d'afficher les valeurs de ce type.
-/

-- Un arbre d'expression arithmétique : soit une constante `const n`, soit une addition `add e1 e2`.
inductive Expr where
  | const (n : Nat) : Expr
  | add (e1 e2 : Expr) : Expr
  deriving Repr

--Exemple : l'expression `(2 + 3) + 5`
def exempleExpr : Expr :=
  Expr.add (Expr.add (Expr.const 2) (Expr.const 3)) (Expr.const 5)

-- Question 1 : Compléter l'interpréteur `eval` qui calcule la valeur d'une `Expr`.
-- Indication : utiliser un `match` sur l'entrée
def eval (e : Expr) : Nat :=
  match e with
  | Expr.const n => n
  | Expr.add e1 e2 => (eval e1) + (eval e2)

#eval eval exempleExpr -- doit afficher 10


-- ==========================================================================
-- ÉTAPE 2 : La machine virtuelle à pile (Stack Machine)
-- ==========================================================================


/-
La machine à pile fonctionne comme une pile en LIFO, elle peut se répresenter comme un tableau :


Instruction        Pile
(départ)           []
push 1             [1]
push 2             [2, 1]
push 3             [3, 2, 1]
add                [5, 1]
-/

-- Les instructions de notre processeur à pile :
-- - `push n` : empile l'entier `n` au sommet de la pile.
-- - `add`    : dépile les deux entiers au sommet de la pile, et empile leur somme.
inductive Instr where
  | push (n : Nat) : Instr
  | add : Instr
  deriving Repr

-- Une pile (`Stack`) est simplement une liste d'entiers (`List Nat`),
-- où le sommet de la pile est la tête de la liste.
abbrev Stack := List Nat


-- Exécution d'UNE seule instruction sur la pile :
-- Attention à l'ordre sur la pile : si on empile `v1` puis `v2`, la pile est `v2 :: v1 :: s`.
-- Donc `add` doit calculer `v1 + v2` !
-- Si la pile contient moins de 2 éléments pour l'addition : on ne fait rien
def runInstr (i : Instr) (s : Stack) : Stack :=
  match i, s with
  | Instr.push n, s          => n :: s
  | Instr.add, v2 :: v1 :: s => (v1 + v2) :: s
  | Instr.add, s             => s




-- Question 2 : Ecrire la fonction `run` qui exécute une liste d'instructions (`List Instr`) séquentiellement sur une pile `s`.
def run (code : List Instr) (s : Stack) : Stack :=
  match code with
  | [] => s
  | h::t => run t (runInstr h s)


-- Petit test : on empile 2, on empile 3, on additionne -> la pile doit contenir [5]
#eval run [Instr.push 2, Instr.push 3, Instr.add] []



-- ==========================================================================
-- ÉTAPE 3 : Le Compilateur (`Expr` → `List Instr`)
--==========================================================================


/-
COMPILER UNE EXPRESSION

Lorsque le code de `e` est exécuté, la valeur obtenue est ajoutée au sommet de la pile.

pour `add e1 e2`, en partant d'une pile `s` le comportement attendu est le suivant :

- on execute e1 :  v1 :: s
- on execute e2 : v2 :: v1 :: s
- on add : (v1 + v2)::s

où `v1` et `v2` sont les valeurs de `e1` et `e2`.

-/

-- Question 3 : Ecrire le compilateur `compile` qui transforme une `Expr` en bytecode `List Instr`.
-- Indication : l'opérateur `++` permet de concaténer deux listes en Lean (`[a] ++ [b] ++ [c]`).
-- Pour compiler `add e1 e2` : on compile `e1`, puis on compile `e2`, puis on exécute `Instr.add`.
def compile (e : Expr) : List Instr :=
  match e with
  | Expr.const a => [Instr.push a]
  | Expr.add a b =>(compile a) ++ (compile b) ++ [Instr.add] -- La list Instr s'execute de gauche a droite : on empile a, on empile b, puis on add

#eval compile exempleExpr
#eval run (compile exempleExpr) [] -- doit etre égal a [10]


-- ==========================================================================
-- ÉTAPE 4 : La preuve de correction du compilateur
--==========================================================================


/-
On souhaite maintenant prouver pour toute entrée, au lieu de juste quelque tests, afin de certifier notre compilateur. La preuve s'effectuera en plusieurs étapes :

1. un lemme sur l'execution de deux morceaux de code à la suite.
2. la correction sur une pile quelconque
3. le cas particulier de la pile vide

Un lemme est un résultat intermédiaire, que l'on peut réutiliser comme n'importe quel théorème.


INDUCTION PLUS GENERALE : `generalizing s`


Dans le cas `i :: rest`, l'exécution continue sur la pile
`runInstr i s`, et non plus sur `s`. Il faut donc une hypothèse de récurrence valable pour N'IMPORTE QUELLE pile.
    sans `generalizing s`   ih : ... pour la pile s fixée
    avec `generalizing s`   ih : ∀ s, ... pour toute pile s

L'hypothèse de récurrence `ih` est valable pour toute pile :
si `t` est une pile, `ih t` est la propriété pour la pile `t`.
C'est une égalité, que l'on peut utiliser pour réécrire le but.
-/



-- il y a plusieurs façons de faire, rewrite ou application de la pile
-- Question 4.1 (Lemme préparatoire) :
-- Pour raisonner sur `code1 ++ code2`, on a besoin de savoir comment `run` se comporte sur une concaténation de programmes : exécuter `c1 ++ c2` sur une pile `s`, c'est exécuter `c1` sur `s`, puis exécuter `c2` sur la pile résultante
--
-- Pour montrer l'egalité, il faut montrer que les piles résultats sont égales
-- Prouvez ce lemme par récurrence sur `c1` (`induction c1 generalizing s`).
-- Dans le cas `nil`, il suffit de simplifier
-- Dans le cas `cons`, dépliez `run`, puis comparez le but avec `ih` : ih étant vraie pour toute pile, il suffit de trouver laquelle correspond au but.
theorem run_append (c1 c2 : List Instr) (s : Stack) :
    run (c1 ++ c2) s = run c2 (run c1 s) := by
    induction c1 generalizing s with
    | nil =>  simp [run]
    | cons a b ih =>
      simp [run]
      apply ih

--Alternative :
theorem run_append_ALT (c1 c2 : List Instr) (s : Stack) :
    run (c1 ++ c2) s = run c2 (run c1 s) := by
    induction c1 generalizing s with
    | nil =>  simp [run]
    | cons a b ih =>
      simp [run]
      rewrite [ih]
      rfl




/-
RÉCURRENCE SUR UN ARBRE (récurrence structurelle)

La preuve suit les constructeurs de `Expr` :
- cas `const n` : prouver la propriété pour une constante ;
- cas `add e1 e2` : la prouver pour l'addition, avec DEUX hypothèses de récurrence, une par sous-expression :
      ih1 : la compilation de e1 est correcte (pour toute pile)
      ih2 : la compilation de e2 est correcte (pour toute pile)

Ici aussi, `generalizing s` est essentiel : `e1` est exécutée sur `s`, mais `e2` est exécutée sur `eval e1 :: s`.

POURQUOI UNE PILE QUELCONQUE ?
On veut finalement le résultat sur `[]`. Mais cette propriété seule est trop faible pour la récurrence, car `e2` ne démarre pas sur une pile vide. On prouve donc un énoncé PLUS GÉNÉRAL, qui est plus facile à démontrer par récurrence.
-/


-- Question 4.2 (Théorème principal avec n'importe quelle pile initiale `s`) :
-- Prouver que pour toute expression `e` et toute pile initiale `s`, exécuter `compile e` sur `s` laisse `(eval e) :: s` sur la pile.
--
-- Il faudra se baser sur `run_append`
--
-- Indication : utiliser `induction e generalizing s`. Dans le cas `add`,
-- utilisez `simp` pour dérouler les fonction, réécrivez avec `ih1`, et `ih2`, toujours en utilisant l'infoview pour savoir ce qu'il reste a calculer
theorem compile_correct_stack (e : Expr) (s : Stack) :
    run (compile e) s = (eval e) :: s := by
induction e generalizing s with
| const n =>
            simp [run]
            simp [eval]
            simp [runInstr]
| add e1 e2 ih1 ih2 =>
            simp [eval]
            simp [compile]
            simp [run_append]
            rewrite [ih1]
            rewrite [ih2]
            simp [run]
            simp [runInstr]


/-
SPÉCIALISER UN THÉORÈME

Un théorème s'applique à des arguments, comme une fonction.

`compile_correct_stack e s` est valable pour toute pile `s` :
on peut choisir la pile qui nous intéresse.

Notez que `[eval e]` est une autre écriture de `eval e :: []`.
-/

-- Question 4.3 :
-- En déduire en une seule ligne (en appliquant `compile_correct_stack`) que sur une pile vide `[]`, le programme compilé renvoie `[eval e]`.
theorem compiler_is_certified (e : Expr) :
    run (compile e) [] = [eval e] := by
    exact compile_correct_stack e []
