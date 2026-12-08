Require Import Gospel.iris.base.
From listz Require Import listz.
From zoo Require Import
  prelude.
From zoo_std Require Import base.
From zoo.language Require Import syntax notations.
From zoo.diaframe Require Import
  diaframe.
Require bucket.

From zoo Require Import options.

Notation to_logical Q :=
  (∀ ϕ, (Q -∗ ϕ) -∗ ϕ)%I (only parsing).

Notation to_wp expr Q :=
  (∀ ϕ, ▷ (Q -∗ ϕ ()%V) -∗ WP expr {{ v, ϕ v }})%I (only parsing).

Section spec.

Context `{zoo_G : !ZooG Σ}.
Notation iProp := (iProp Σ).

Section ITERATION.

(* The program type of iterated elements.  This is typically just
[val] however there are cases where it is convenient to instantiate
this with another type.  For instance, if you are iterating over a
collection of key-value pairs, you will produce two program values at
each iteration step.  In this case, it is better to have [_A] be [val
* val]. *)
Context {_A : Type}.

(* The logical type of produced elements *)
Context {A : Type}.

(* The logical type of produced elements after the consumer has
   applied some transformation on them. *)
Context {B : Type}.

Variable permitted : list A -> Prop.
Variable complete : list A -> Prop.

(* Ownership of produced elements.  *)
Variable E : _A -> A -> iProp.
(* Ownership of consumed elements. *)
Variable E' : _A -> B -> iProp.
(* Ownership of the collection to begin iteration *)
Variable elements : iProp.
(* Ownership of the collection after elements have been consumed. *)
Variable elements' : list B -> iProp.

Definition _ITER
  (body : _A -> iProp -> iProp)
  (loop : iProp -> iProp)
  (inv : list A -> list B -> iProp)
  :=
  □ (∀ h1 h2 _x x c,
     E _x x -∗
     inv h1 c -∗
     ⌜ h2 = h1 ++ {[x]} ⌝ -∗
     ⌜ permitted h2 ⌝ -∗
     body _x (∃ y, inv h2 (c ++ {[y]}) ∗ E' _x y)) -∗
  inv [] [] -∗
  ⌜ permitted [] ⌝ -∗
  elements -∗
  loop (∃ h c', ⌜ complete h ⌝ ∗ inv h c' ∗ elements' c')%I.

Definition ITER_LOGICAL := _ITER (λ _ Q, to_logical Q) (λ Q, to_logical Q).

Definition ITER (body : _A -> expr) (loop : expr) :=
  _ITER (λ x Q, to_wp (body x) Q) (λ Q, to_wp loop Q).

End ITERATION.

Section PITERATION.

Definition iter_spec _A A :=
    (_A -> A -> iProp) ->
    (_A -> A -> iProp) ->
    iProp ->
    (list A -> iProp) ->
    (_A -> expr) ->
    expr ->
    (list A -> list A -> iProp) ->
    Prop.

Definition PITER {_A A}
  (spec : iter_spec _A A) E elements body loop inv :=
  spec E E elements (λ _, elements)
    body loop
    (λ h c, ⌜ h = c ⌝ ∗ inv h)%I.

Context {_A : Type}.

(* The logical type of produced elements *)
Context {A : Type}.

Variable permitted : list A -> Prop.
Variable complete : list A -> Prop.

(* Ownership of produced elements.  *)
Variable E : _A -> A -> iProp.
(* Ownership of the collection to begin iteration *)
Variable elements : iProp.
(* Ownership of the collection after elements have been consumed. *)
Variable elements' : list A -> iProp.
(* The loop body *)
Variable body : _A -> expr.
(* The loop expression *)
Variable loop : expr.

Variable inv : list A -> iProp.

Lemma is_persistent :
  @ITER _A A A permitted complete E E
    elements elements' body loop (λ h c, ⌜ h = c ⌝ ∗ inv h)%I ->
  (∀ h, elements' h -∗ ⌜ complete h ⌝ -∗ elements) ->
  PITER (@ITER _A A A permitted complete)
    E elements body loop inv.
Proof.
  unfold PITER, ITER, _ITER.
  iIntros "%Hspec %Helts #Hstep (_ & Hinv) % ? %ϕ Hϕ".
  wp_apply (Hspec with "[$] [$Hinv //] [//] [$]").
  iSteps. iApply (Helts with "[$] [//]").
Qed.

End PITERATION.
Section Macros.

Context {_A A B : Type}.

Definition ITER_SEQ seq :=
  @ITER _A A B
    (λ h, h `prefix_of` seq)
    (λ h, h = seq).

Context {K : Type}.

Definition complete_key (k : K) (xs : gmap K (list A)) (history : list (K * A)) :=
  bucket.filter_key k history = reverse (xs !!! k).

Definition complete (xs : gmap K (list A)) h := ∀ k, complete_key k xs h.

Definition permitted (xs : gmap K (list A)) history :=
    ∀ k, bucket.filter_key k history `prefix_of` (reverse (xs !!! k)).

Variable K' : val -> K -> iProp.
Context `{PK: ∀ _k k, Persitent (K' _k k)}.

Definition Pair {A} A' (_e : val * _A) e : iProp :=
  ∃ k (v : A), let (_k, _v) := _e in
         ⌜ e = (k, v) ⌝ ∗ K' _k k ∗ A' _v v.

Definition ITER_MAP_REV m A' (B' : _A -> B -> iProp) :=
  @ITER (val * _A) (K * A) (K * B)
    (permitted m)
    (complete m)
    (Pair A') (Pair B').

End Macros.
End spec.
