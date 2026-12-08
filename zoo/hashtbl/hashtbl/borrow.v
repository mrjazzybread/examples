From zoo.language Require Import syntax notations.
From zoo_std Require Import base.
Require Import Gospel.iris.base.

Inductive borrow (A : Type) : Type :=
 | Borrowed : val -> borrow A
 | Owned : val -> A -> borrow A.

Arguments Borrowed {A}.
Arguments Owned {A}.

Global Instance Borrow_inh A : Inhabited (borrow A) :=
  populate (Borrowed ()).

Definition value {V} (v : borrow V) :=
  match v with
  |Borrowed v => v
  |Owned v _ => v
  end.

Definition available {V} (v : borrow V) :=
  match v with Borrowed _ => False | Owned _ _ => True end.

Definition Borrow `{zoo_G : !ZooG Σ} {V} (R : val -> V -> iProp Σ) _v v :=
  match v with
  |Borrowed v => Primitives.Val _v v
  |Owned _v' m => (⌜ _v' = _v ⌝ ∗ R _v m)%I
  end.
