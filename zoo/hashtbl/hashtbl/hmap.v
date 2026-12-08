From zoo Require Import
  prelude.
Require Import Gospel.iris.base.
Require Import stdpp.gmap.
Require Import hashtbl_mli.
Require Import listz.listz.
Open Scope Z.

Section hmap.

Context {K V : Type}.
Context `{IhK : Inhabited K}.
Context `{IhV : Inhabited V}.
Notation hmap := (gmap K (list V)).

Lemma lookup_total_empty_list (m : hmap) k :
    m !! k = None ->
    m !!! k = [].
Proof.
  intros H. rewrite lookup_total_alt.
  by rewrite H.
Qed.

Lemma lookup_total_non_empty_list :
  forall (m : hmap) k x t,
    m !!! k = x :: t ->
    m !! k = Some(x :: t).
Proof.
  intros m k x t H.
  rewrite lookup_total_alt in H.
  destruct (m !! k); simpl in *; f_equal; done.
Qed.

Lemma lookup_total_Some :
  ∀ (m : hmap) k,
    m !! k ≠ None →
    m !! k = Some (m !!! k).
Proof.
  intros.
  remember (m !! k) as l.
  destruct l as [l|]. 2: done.
  by erewrite lookup_total_correct.
Qed.

Hint Rewrite
  lookup_total_Some
  lookup_total_empty_list
  using done : cmap.

Hint Rewrite
  (fin_maps.lookup_total_insert_ne (M:=gmap K) (A:=list V))
  (fin_maps.lookup_total_insert_eq (M:=gmap K) (A:=list V))
  using done : cmap.

Ltac hmap := autorewrite with cmap.

Tactic Notation "hmap" "in" hyp(h) :=
  autorewrite with cmap in h.

Tactic Notation "hmap" "in" "*" :=
  autorewrite with cmap in *.

Definition _add (m : hmap) (k : K) (v : V) := <[k:= v :: m !!! k]> m.

Lemma add_lookup_eq :
  forall m k v, _add m k v !!! k = v :: m !!! k.
Proof.
  intros.
  unfold _add.
  by hmap.
Qed.

Lemma add_lookup_neq :
  forall m k k' v,
    k ≠ k' →
    _add m k v !!! k' = m !!! k'.
Proof.
  intros.
  unfold _add.
  by hmap.
Qed.

Definition rm (m : hmap) k :=
  <[k:=tl (m !!! k)]> m.

Definition rm_add (m : hmap) k v :=
  _add (rm m k) k v.

Notation cardinality := (@hashtbl٠cardinality V K).

Lemma cardinality_empty :
  cardinality (∅ : hmap) = 0.
Proof.
  unfold cardinality. simpl.
  apply map_fold_empty.
Qed.

Ltac tc := eauto with typeclass_instances lia.

Lemma cardinality_insert_fresh :
  forall m k l n,
    cardinality m = n ->
    m !! k = None ->
    cardinality (<[k:=l]>m) = (length l + n)%Z.
Proof.
  simpl.
  intros.
  subst n.
  unfold cardinality. simpl.
  rewrite map_fold_insert; tc.
  rewrite Z.add_comm. f_equal.
Qed.

Lemma cardinality_nonneg :
  ∀ m, cardinality m >= 0.
Proof.
  simpl. intros.
  induction m as [|k l] using map_first_key_ind.
  - by rewrite cardinality_empty.
  - erewrite cardinality_insert_fresh; eauto.
    pose (length_nonneg l). lia.
Qed.

Lemma cardinality_delete_present :
  forall m k l n,
    cardinality m = n ->
    m !! k = Some l ->
    (cardinality (delete k m) + length l)%Z = n.
Proof.
  simpl. intros. subst n. unfold cardinality. simpl.
  erewrite map_fold_delete with (m:=m); tc.
Qed.

Lemma cardinality_delete_present_alt :
  forall m k l n,
    cardinality m = n ->
    m !! k = Some l ->
    cardinality (delete k m) = (n - length l)%Z.
Proof.
  simpl.
  intros. subst. unfold cardinality. simpl.
  erewrite map_fold_delete with (m:=m) (R:=eq); tc.
  by rewrite Z.add_simpl_r.
Qed.

Lemma cardinality_insert :
  forall (m : hmap) k l n,
    cardinality m = n ->
    cardinality (<[k:=l]>m) = (n + length l - length (m !!! k))%Z.
Proof.
  simpl.
  intros m k l n H1.
  destruct (decide (m !! k = Datatypes.None)).
  - hmap. erewrite cardinality_insert_fresh by auto.
    length. lia.
  - rewrite <- insert_delete_eq.
    erewrite cardinality_insert_fresh with (n:=(n - length (m !!! k))%Z).
    + lia.
    + erewrite <- cardinality_delete_present_alt; auto with lia.
      by hmap.
    + simpl. by rewrite lookup_delete_eq.
Qed.

Lemma cardinality_delete :
  forall (m : hmap) n k,
    cardinality m = n ->
    cardinality (delete k m) = (n - length (m !!! k))%Z.
Proof.
  simpl.
  intros m n k H1.
  remember (m !! k) as l eqn:E.
  destruct l as [l|].
  + erewrite cardinality_delete_present_alt; eauto.
    simpl in *.
    rewrite <- E. f_equal. symmetry.
    by apply lookup_total_correct.
  + hmap. length. by rewrite delete_id.
Qed.

Ltac cinsert n := erewrite cardinality_insert by auto.

Lemma cardinality_add :
  forall m n k v,
    cardinality m = n ->
    cardinality (_add m k v) = (n + 1)%Z.
Proof.
  intros.
  unfold _add.
  cinsert n.
  length. lia.
Qed.

Lemma cardinality_rm_empty :
  forall m n k,
    cardinality m = n ->
    m !!! k = [] ->
    cardinality (rm m k) = n%Z.
Proof.
  simpl.
  intros m n k H1 H2.
  unfold rm.
  cinsert n.
  rewrite H2. by length.
Qed.

Lemma cardinality_rm :
  forall m n k,
    cardinality m = n ->
    m !!! k ≠ [] ->
    cardinality (rm m k) = (n - 1)%Z.
Proof.
  simpl. intros.
  unfold rm.
  cinsert n.
  remember (m !!! k) as l.
  destruct l. done.
  subst. simpl in *.
  by length.
Qed.

Lemma cardinality_rm_add_empty :
  forall m n k v,
    cardinality m = n ->
    m !!! k = [] ->
    cardinality (rm_add m k v) = (n + 1)%Z.
Proof.
  intros.
  unfold rm_add.
  erewrite cardinality_add by auto.
  erewrite cardinality_rm_empty by auto.
  lia.
Qed.

Lemma cardinality_rm_add :
  forall m n k v,
    cardinality m = n ->
    m !!! k ≠ [] ->
    cardinality (rm_add m k v) = n.
Proof.
  intros.
  unfold rm_add.
  erewrite cardinality_add by auto.
  erewrite cardinality_rm by auto. lia.
Qed.

Lemma cardinality_empty_lists :
  forall (m : hmap),
    (∀ k, length (m !!! k) = 0) →
    cardinality m = 0.
Proof.
  simpl. intros m Hempty.
  induction m as [|k v m Hnone Hfirst Ih] using map_first_key_ind.
  unfold cardinality. simpl in *.
  by rewrite map_fold_empty.
  erewrite cardinality_insert with (n:=0).
  - hmap. list. specialize Hempty with k.
    by rewrite fin_maps.lookup_total_insert_eq in Hempty.
  - apply Ih. intros k'.
    specialize Hempty with k'.
    erewrite fin_maps.lookup_total_insert in Hempty.
    case_decide; auto.
    subst. by hmap.
Qed.

End hmap.

Hint Rewrite
  @lookup_total_Some
  @lookup_total_empty_list
  using done : cmap.

Ltac hmap :=
  repeat (rewrite (fin_maps.lookup_total_insert_ne); first done);
  repeat rewrite (fin_maps.lookup_total_insert_eq);
  autorewrite with cmap.

Tactic Notation "hmap" "in" hyp(h) :=
  repeat (rewrite (fin_maps.lookup_total_insert_ne) in h; last done);
  repeat rewrite (fin_maps.lookup_total_insert_eq) in h;
  autorewrite with cmap in h.

Lemma cardinality_extensionality
  {K} {V1 V2} `{Inhabited K} `{Inhabited V1} `{Inhabited V2} :
  ∀ (m1 : gmap K (list V1)) (m2 : gmap K (list V2)),
    (∀ k, length (m1 !!! k) = length (m2 !!! k)) →
    hashtbl٠cardinality m1 = hashtbl٠cardinality m2.
Proof.
  induction m1 as [|k v m1 Hnone Hfirst Ih] using map_first_key_ind;
    intros m2 HLookup.
  - rewrite cardinality_empty.
    rewrite cardinality_empty_lists; auto.
    intros k. specialize HLookup with k.
    rewrite lookup_total_empty in HLookup.
    by rewrite- HLookup.
  - erewrite cardinality_insert by auto.
    hmap. erewrite Ih with (delete k m2).
    { erewrite cardinality_delete; auto.
      specialize HLookup with k.
      hmap in HLookup.
      rewrite HLookup. by list. }
    { intros k'.
      destruct (decide (k = k')).
      - subst. rewrite fin_maps.lookup_total_delete_eq.
        by hmap.
      - rewrite fin_maps.lookup_total_delete_ne; auto.
       specialize HLookup with k'.
       by hmap in HLookup. }
Qed.
