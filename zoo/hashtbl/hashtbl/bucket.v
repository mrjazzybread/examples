Require Import Gospel.iris.base.
Require Import stdpp.base.
Require Import stdpp.list.
Require Import listz.listz.

Hint Rewrite
  @elem_of_cons
  @not_elem_of_cons : clist.

Ltac filter := autorewrite with cfilter; autorewrite with ufilter.

Section assoc_list.

Context {K V : Type}.
Context `{IhV: Inhabited V}.
Context `{IhK: Inhabited K}.

Notation bucket := (list (K * V)).

Definition filter_key k (l : bucket) :=
  snd <$> base.filter (fun (x: K * V) => let (k', _) := x in k' = k) l.

Lemma filter_key_nil k :
  filter_key k [] = [].
Proof.
  done.
Qed.

Lemma filter_key_cons_True k v (l : bucket) :
  filter_key k ((k, v) :: l) = v :: filter_key k l.
Proof.
  unfold filter_key.
  by rewrite filter_cons_True.
Qed.

Lemma filter_key_cons_False k k' v (l : bucket) :
  k ≠ k' →
  filter_key k ((k', v) :: l) = filter_key k l.
Proof.
  unfold filter_key. intros.
  by rewrite filter_cons_False.
Qed.

Lemma filter_key_cons k k' v l :
  filter_key k ((k', v) :: l) =
    if decide (k = k') then
      v :: filter_key k l
    else
      filter_key k l.
Proof.
  unfold filter_key.
  rewrite filter_cons.
  case_decide.
  - by rewrite decide_True.
  - by rewrite decide_False.
Qed.

Hint Rewrite
  filter_key_cons_False
  filter_key_cons_True using done : cfilter.

Hint Rewrite
  filter_key_cons
  filter_key_nil : ufilter.

Fixpoint remove_assoc (k : K) (l : bucket) :=
  match l with
  |[] => []
  |(k', v) :: t =>
     if (decide (k = k'))
     then t
     else
       (k', v) :: remove_assoc k t
  end.

(* Lemmas for filtering association lists *)

Lemma filter_key_nin :
  forall (k : K) b,
    (∀ v : V, (k, v) ∉ b) ->
    filter_key k b = [].
Proof.
  intros k b H1.
  induction b as [|[k' v] t Ih]; first auto.
  filter. case_decide.
  - specialize H1 with v. list in H1.
    destruct H1. by subst.
  - apply Ih. intros v'.
    specialize H1 with v'. list in H1. by destruct H1.
Qed.

(* Association lists *)

Hint Resolve not_elem_of_nil : gospel.

Ltac gospel := auto with gospel.

Lemma remove_assoc_in :
  forall l k k' v,
    (k', v) ∈ remove_assoc k l ->
    (k', v) ∈ l.
Proof.
  intros l k k' v H1.
  induction l as [|[k'' v'] t Ih]; first gospel.
  simpl in *. case_decide; subst; list; auto.
  list in H1. destruct H1; auto.
Qed.

(* The list of bindings for [k] in [remove_assoc_list l] is equal to
   [tl (filter_key k l)] *)

Lemma remove_assoc_bucket_eq :
  forall k b b',
    b' = remove_assoc k b ->
    filter_key k b' = tl (filter_key k b).
Proof.
  intros k b.
  induction b as [|[k' v] t Ih]; simpl; intros b' H1; subst b'. auto.
  case_decide; subst; filter; auto.
Qed.

(* The list of bindings for [k'] in [remove_assoc_list k b] is equal
   to the list of bindings for [k'] in [l], provided that [k' ≠ k].*)

Lemma remove_assoc_bucket_ne :
  forall k k' b b',
    b' = remove_assoc k b ->
    k' ≠ k ->
    filter_key k' b' = filter_key k' b.
Proof.
  intros k k' b.
  induction b as [|[k'' v] t Ih]; simpl; intros b' H1 H2; subst b'; auto.
  case_decide.
  - subst. by filter.
  - filter. case_decide; auto. subst.
    by rewrite Ih.
Qed.

Lemma filter_key_app k b1 b2 :
  filter_key k (b1 ++ b2) =
    filter_key k b1 ++ filter_key k b2.
Proof.
  unfold filter_key.
  rewrite filter_app.
  by rewrite fmap_app.
Qed.

End assoc_list.

Hint Rewrite
  @filter_key_cons_False
  @filter_key_cons_True using done : cfilter.

Hint Rewrite
  @filter_key_cons
  @filter_key_nil
  @filter_key_app : ufilter.
