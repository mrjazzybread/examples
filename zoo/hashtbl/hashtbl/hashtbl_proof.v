Require Import Gospel.iris.base.
Require Import hashtbl_mli.
Require Export hashtbl__types hashtbl__code.
Require Import stdpp.gmap.

From zoo Require Import
  prelude.

From zoo_std
  Require Import array option list bqueue for_.

From zoo.language Require Import
  typeclasses
  notations.

From zoo.diaframe Require Import
  diaframe.

From zoo Require Import options.

Require Import iris.algebra.dfrac.
From listz Require Import listz.
Notation len := length.

Implicit Types ℓ : location.

Lemma drop_cons A (x : A) l i :
  i >= 0 ->
  drop (i + 1) (x::l) = drop i l.
Proof.
  unfold drop. case_decide; try lia.
  intro. rewrite decide_False; try lia.
  assert (Hs: ₊(i + 1) = S ₊i).
  { lia. }
  rewrite Hs. by rewrite skipn_cons.
Qed.

Lemma drop_ge_nil A n (l : list A) :
  drop n l = [] ->
  n > 0 ->
  n >= len l.
Proof.
  intros H ?.
  unfold drop in H.
  destruct decide; try lia.
  apply drop_nil_inv in H.
  unfold len. lia.
Qed.

Lemma listz_insert_cons_r {A} (i : Z) l (x : A) y:
  (0 < i) → <[i:=x]> (y :: l) = y :: <[(i - 1):=x]> l.
Proof.
  intros.
  unfold insert, list_insert, listz_insert.
  rewrite decide_False; try lia.
  rewrite insert_cons_r; try lia.
  destruct decide; repeat f_equal; lia.
Qed.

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

Ltac iPack :=
  repeat (try iSplit; (try iExists _)); try iPureIntro.

Notation to_wp expr Q :=
  (∀ ϕ, ▷ (∀ x, Q x -∗ ϕ x) -∗ WP expr {{ v, ϕ v }})%I (only parsing).

Notation to_pure_wp Q := (∀ ϕ, (Q -∗ ϕ) -∗ ϕ)%I (only parsing).

Section spec.
Context `{zoo_G : !ZooG Σ}.
Notation iProp := (iProp Σ).

Lemma ex_erase_unit (P : unit -> iProp) : (∃ (x : ()), P x) ⊢ P ().
Proof.
  iSteps. by destruct x.
Qed.

Lemma forall_erase_unit (P : unit -> iProp) : ∀ x : unit, P x ⊢ P ().
Proof.
  intro x. destruct x. iSteps.
Qed.

End spec.

Ltac clear_noise :=
  try
    (iEval (setoid_rewrite bi.sep_emp;
            setoid_rewrite ex_erase_unit;
            setoid_rewrite forall_erase_unit)).

Module Proofs : hashtbl_mli.Obligations.
Section spec.

Context `{zoo_G : !ZooG Σ}.
Notation iProp := (iProp Σ).
Context {K : Type}.
Context `{IhK: Inhabited K}.
Variable K' : val -> K -> iProp.

Definition Borrow {V} (R : val -> V -> iProp) _v v :=
  match v with
  |Borrowed v => Primitives.Val _v v
  |Owned _v' m => (⌜ _v' = _v ⌝ ∗ R _v m)%I
  end.

Lemma array٠set𑁒spec t (i : Z) vs (v : val) :
  {{{
        array_model t (DfracOwn 1) vs
  }}}
    array٠set t #i v
    {{{
          RET ();
          array_model t (DfracOwn 1) (<[i := v]> vs)
    }}}.
Proof.
Admitted.

Lemma array٠size𑁒spec t dq vs :
    {{{
      array_model t dq vs
    }}}
      array٠size t
    {{{
      RET #(len vs);
      array_model t dq vs
    }}}.
Proof.
Admitted.

Lemma array٠get𑁒spec t (i : Z) dq vs v :
    {{{
      array_model t dq vs ∗
      ( ⌜0 ≤ i < length vs⌝%Z -∗
        ⌜vs !! i = Some v⌝
      )
    }}}
      array٠get t #i
    {{{
      RET v;
      ⌜0 ≤ i < length vs⌝%Z ∗
      array_model t dq vs
    }}}.
Proof.
Admitted.

Lemma array٠make_spec sz v :
  {{{ ⌜0 ≤ sz⌝%Z }}}
    array٠make #sz v
  {{{ t, RET t; array_model t (DfracOwn 1) (replicate sz v) }}}.
Proof.
Admitted.

Notation hmap V := (gmap K (list V)).
Notation bucket V := (list (K * V)) (only parsing).

Parameter hash : K -> Z.
Notation indexZ k len := (hash k mod len)%Z.

Section Hashtbl.

Context {V : Type}.
Context `{IhV: Inhabited V}.
Notation hmap := (hmap V).
Notation bucket := (bucket V).

Notation filter_key k l :=
  (base.filter (fun (x: K * V) => let (k', _) := x in k' = k) l).

Notation cardinality := (hashtbl٠cardinality (K:=K) (V:=V)).

Axiom hashtbl٠hash_spec : ∀ _k k,
  {{{ K' _k k }}}
    hashtbl٠hash _k
  {{{ r, RET #r; K' _k k ∗ ⌜ r = hash k ⌝ }}}.

Axiom hash_nonneg : ∀ k, hash k >= 0.

Lemma hashtbl٠index_spec _k k n:
  {{{ K' _k k ∗ ⌜ n >= 0 ⌝ }}}
    hashtbl٠index _k #n
  {{{ r, RET #r; K' _k k ∗ ⌜ r = indexZ k n ⌝ }}}.
Proof.
  iIntros "%ϕ [? %] Hϕ".
  wp_rec. wp_pures.
  wp_apply (hashtbl٠hash_spec with "[$]").
  iIntros "% [? %]". wp_pures.
  iApply "Hϕ". iFrame. iPureIntro.
  pose (hash_nonneg k). subst.
  apply Z_rem_mod; lia.
Qed.

Section spatial.
Variable V' : val -> V -> iProp.

Notation filter_key k l :=
  (base.filter (fun (x: K * V) => let (k', _) := x in k' = k) l).

Fixpoint Bucket (_b : val) (b : bucket) : iProp :=
  match b with
  |[] => ⌜ _b = §Nil%V ⌝
  |cons x t =>
     let (k, v) := x in
     ∃ ℓ _t _k _v,
       ⌜ _b = #ℓ ⌝ ∗ ℓ ↦ₕ Header §Cons 3 ∗ ℓ.[key] ↦ _k ∗
       ℓ.[data] ↦ _v ∗ ℓ.[next] ↦ _t ∗
       K' _k k ∗ V' _v v ∗ Bucket _t t
  end.

Fixpoint Tbl vs l : iProp :=
  match l with
  |[] => ⌜ vs = [] ⌝
  |b :: t => ∃ _b xs,
    ⌜ vs = _b :: xs ⌝ ∗ Bucket _b b ∗ Tbl xs t
end.

(* Relates a list of buckets to a finite map of keys to lists of
   values, where [n] is the length of the [tbl].  For every key [k],
   [m !!! k] returns the list of values mapped to [k] in [tbl].
   If [k] is not in [tbl], [m !!! k] returns the empty list. *)
Definition valid_buckets (n : Z) (tbl : list bucket) (m : hmap) : Prop :=
  forall i b k,
    indexZ k n = i ->
    b = filter_key k (tbl !!! i) ->
    m !!! k = snd <$> b.

(* If a key [k] is in a bucket of index [i], then [i] must correspond
   to the hash of [k]. *)
Definition no_garbage (n : Z) (tbl : list bucket) : Prop :=
  forall i k v,
    listz.valid i tbl ->
    (k, v) ∈ (tbl !!! i) ->
    indexZ k n = i.

Definition HashtblArray (h : val) (m : hmap) : iProp :=
  ∃ (v : list val) tbl n, array_model h (DfracOwn 1) v ∗
           Tbl v tbl ∗
           ⌜ n = len tbl ⌝ ∗ ⌜0 < n⌝%Z ∗
           ⌜ no_garbage n tbl ⌝ ∗ ⌜ valid_buckets n tbl m ⌝.

Notation cardinality := (hashtbl٠cardinality (K:=K) (V:=V)).

Definition Hashtbl (h : val) (m : hmap) : iProp :=
  ∃ ℓ arr (c : Z),
    ⌜ h = #ℓ ⌝ ∗ ℓ.[buckets] ↦ arr ∗ HashtblArray arr m
                     ∗ ℓ.[size] ↦ #c ∗ ⌜ c = cardinality m ⌝.

Lemma insert_Tbl vs tbl ℓ _k _v k v b i :
  ⌜ valid i vs ⌝ -∗
  ⌜ b = tbl !!! i ⌝ -∗
  Tbl vs tbl -∗
  ℓ.[key] ↦ _k -∗
  ℓ.[data] ↦ _v -∗
  ℓ.[next] ↦ (vs !!! i) -∗
  ℓ ↦ₕ Header §Cons 3 -∗
  K' _k k -∗
  V' _v v -∗
  Tbl (<[i:=#ℓ]> vs) (<[i:=(k, v) :: b]> tbl).
Proof.
  iIntros "Hv Hb Htbl ? ? Hnext ? ? ?".
  iInduction tbl as [|x t Ih] forall (i b vs);
    iDestruct "Hv" as "%"; iDestruct "Hb" as "%".
  - length in *. iDestruct "Htbl" as "%".
    subst. by do 2 (rewrite list_insert_ge; try (length; lia)).
  - destruct (decide (i = 0)).
    { subst. simpl. iFrame.
      iDestruct "Htbl" as "(% & % & % & ? & ?)".
      subst vs. iFrame. iExists _. repeat iSplit; eauto. }
    simpl. iDestruct "Htbl" as "(% & % & -> & ? & Htbl)".
    do 2 (rewrite listz_insert_cons_r; try lia).
    simpl. iFrame.
    iExists _. iSplit; eauto.
    iApply ("Ih" with "[] [] [$] [$] [$] [Hnext] [$] [$] [$]").
    + iPureIntro. length in *. lia.
    + by rewrite lookup_total_cons_ne_0 in H0; try lia.
    + by rewrite lookup_total_cons_ne_0; try lia.
Qed.

Lemma Tbl_len vs tbl :
  Tbl vs tbl -∗
    Tbl vs tbl ∗ ⌜ len vs = len tbl ⌝.
Proof.
  iIntros "Tbl". iInduction tbl as [|h t Ih] forall (vs); simpl Tbl.
  + iDestruct "Tbl" as "%". by subst.
  + iDestruct "Tbl" as "(% & % & % & ? & Tbl)".
    subst. length.
    iSpecialize ("Ih" $! xs).
    iApply "Ih" in "Tbl".
    iDestruct "Tbl" as "(? & <-)".
    by iFrame.
Qed.

Lemma Tbl_peek _tbl tbl b i :
    Tbl _tbl tbl -∗
    ⌜ b = tbl !!! i ⌝ -∗
    ⌜ valid i _tbl ⌝ -∗
    (Bucket (_tbl !!! i) b ∗
       (Bucket (_tbl !!! i) b -∗ Tbl _tbl tbl)).
Proof.
  iIntros "Htbl Hb Hv".
  iPoseProof (Tbl_len _tbl tbl with "Htbl") as "[Htbl %H]".
  rewrite H. clear H.
  iInduction tbl as [|x t Ih] forall (i b _tbl);
    iDestruct "Hb" as "%"; iDestruct "Hv" as "%";
    length in *; try lia.
  iSimpl in "Htbl".
  iDestruct "Htbl" as "(% & % & % & ? & ?)".
  subst _tbl.
  destruct (decide (i = 0)).
  - subst i b.
    do 2 rewrite lookup_total_cons_eq_0.
    iFrame. iIntros. by iFrame.
  - iDestruct ("Ih" with "[] [] [$]") as "[Hb Htail]".
    + iPureIntro.
      by rewrite lookup_total_cons_ne_0 in H.
    + iPureIntro. lia.
    + subst b. do 2 (rewrite lookup_total_cons_ne_0; try lia).
      iFrame. iIntros.
      simpl. iFrame. iExists _. iSplit; eauto. by iStep.
Qed.

Lemma Tbl_remove i n _tbl tbl :
  ⌜ Z.to_nat i = n ⌝ -∗
  ⌜ i >= 0 ⌝ -∗
  ⌜ i < len _tbl ⌝ -∗
  Tbl (drop i _tbl) (drop i tbl) -∗
    Bucket (_tbl !!! i) (tbl !!! i) ∗
    Tbl (drop (i + 1) _tbl) (drop (i + 1) tbl).
Proof.
  iInduction n as [|n' Ih] forall (i tbl _tbl);
  iIntros "% % % Htbl".
  - assert (i = 0). { lia. } subst i.
    do 2 rewrite drop_none. destruct tbl.
    + simpl. iDestruct "Htbl" as "%". subst.
      by length in *.
    + simpl.
      iDestruct "Htbl" as "(%_b & %xs & -> & ? & ?)".
      iFrame.
  - assert (Hi: i = i - 1 + 1). lia.
    destruct tbl.
    + rewrite lookup_total_nil. destruct _tbl.
      { by do 2 rewrite drop_nil. }
      { do 2 rewrite drop_nil. simpl.
        iDestruct "Htbl" as "%".
        rewrite drop_cons; try lia.
        apply drop_ge_nil in H2; lia.
      }
    + destruct _tbl.
      { length in *. lia. }
      { do 2 (rewrite lookup_total_cons_ne_0; try lia).
        do 2 (rewrite drop_cons; try lia).
        rewrite{5 6} Hi.
        iApply "Ih"; try (iPureIntro; length in *; lia).
        rewrite{1 2} Hi.
        by do 2 (rewrite drop_cons; try lia).
      }
Qed.
End spatial.
Lemma indexZ_range :
  ∀ A k (l : list A), length l > 0 -> valid (indexZ k (length l)) l.
Proof.
  intros.
  pose (hash_nonneg k).
  lia.
Qed.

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
  induction b as [|[k' v] t Ih]; auto.
  rewrite filter_cons_False.
  - specialize H1 with v.
    rewrite not_elem_of_cons in H1.
    destruct H1.
    intros H3. by subst.
  - apply Ih. intros v'.
    specialize H1 with v'.
    rewrite not_elem_of_cons in H1.
    by destruct H1.
Qed.

Hint Rewrite
  @filter_nil
  @filter_cons_False
  @filter_cons_True
  using done : cfilter.

Ltac filter := autorewrite with cfilter.

Lemma filter_key_cons :
  forall k k' v b1 b2,
    filter_key k b1 = filter_key k b2 ->
    filter_key k ((k', v)::b1) = filter_key k ((k', v) :: b2).
Proof.
  intros.
  destruct (decide (k = k')).
  + subst. filter. by f_equal.
  + by filter.
Qed.

(* Association lists *)

(* [l' = remove_assoc_list k l] returns a list [l'] where the first
   binding of key [k] is removed.
   If no such binding exists then [l' = l]. *)
Fixpoint remove_assoc_list (k : K) (l : bucket) :=
  match l with
  |[] => []
  |(k', v) :: t =>
     if (decide (k = k'))
     then t
     else
       (k', v) :: remove_assoc_list k t
  end.

(* If a binding is in the result of [remove_assoc_list], then it was
in the original association list *)

Lemma remove_assoc_in :
  forall l k k' v,
    (k', v) ∈ remove_assoc_list k l ->
    (k', v) ∈ l.
Proof.
  intros l k k' v H1.
  induction l as [|[k'' v'] t Ih]; simpl in H1.
  + by apply not_elem_of_nil in H1.
  + destruct decide in H1; apply elem_of_cons; auto.
    apply elem_of_cons in H1 as [H1 | H1]; auto.
Qed.

(* The list of bindings for [k] in [remove_assoc_list l] is equal to
   [tl (filter_key k l)] *)

Lemma remove_assoc_bucket_eq :
  forall k b b',
    b' = remove_assoc_list k b ->
    filter_key k b' = tl (filter_key k b).
Proof.
  intros k b.
  induction b as [|[k' v] t Ih]; simpl; intros b' H1; subst b'. auto.
  case_decide.
  - subst. by filter.
  - filter. auto.
Qed.

(* The list of bindings for [k'] in [remove_assoc_list k b] is equal
   to the list of bindings for [k'] in [l], provided that [k' ≠ k].*)

Lemma remove_assoc_bucket_ne :
  forall k k' b b',
    b' = remove_assoc_list k b ->
    k' ≠ k ->
    filter_key k' b' = filter_key k' b.
Proof.
  intros k k' b.
  induction b as [|[k'' v] t Ih]; simpl; intros b' H1 H2; subst b'; auto.
  case_decide.
  - subst. by filter.
  - apply filter_key_cons. by apply Ih.
Qed.

Hint Resolve
  indexZ_range : zarith.

Locate zoo.common.list.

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

Lemma cardinality_empty :
 cardinality ∅ = 0.
Proof.
  unfold cardinality. simpl.
  apply map_fold_empty.
Qed.

Lemma cardinality_insert_fresh :
  forall m k l n,
    cardinality m = n ->
    m !! k = None ->
    cardinality (<[k:=l]>m) = (len l + n)%Z.
Proof.
  simpl.
  intros.
  subst n.
  unfold cardinality. simpl.
  rewrite map_fold_insert; eauto with lia.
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

Ltac tc := eauto with typeclass_instances lia.

Lemma cardinality_delete_present :
  forall m k l n,
    cardinality m = n ->
    m !! k = Some l ->
    (cardinality (delete k m) + len l)%Z = n.
Proof.
  simpl. intros. subst n. unfold cardinality. simpl.
  erewrite map_fold_delete with (m:=m); tc.
Qed.

Lemma cardinality_delete_present_alt :
  forall m k l n,
    cardinality m = n ->
    m !! k = Some l ->
    cardinality (delete k m) = (n - len l)%Z.
Proof.
  simpl.
  intros. subst. unfold cardinality. simpl.
  erewrite map_fold_delete with (m:=m) (R:=eq); tc.
  by rewrite Z.add_simpl_r.
Qed.

Lemma cardinality_insert :
  forall (m : hmap) k l n,
    cardinality m = n ->
    cardinality (<[k:=l]>m) = (n + len l - len (m !!! k))%Z.
Proof.
  simpl.
  intros m k l n H1.
  destruct (decide (m !! k = Datatypes.None)).
  - hmap. erewrite cardinality_insert_fresh by auto.
    length. lia.
  - rewrite <- insert_delete_eq.
    erewrite cardinality_insert_fresh with (n:=(n - len (m !!! k))%Z).
    + lia.
    + erewrite <- cardinality_delete_present_alt; auto with lia.
      by hmap.
    + simpl. by rewrite lookup_delete_eq.
Qed.

Lemma cardinality_delete :
  forall m n k,
    cardinality m = n ->
    cardinality (delete k m) = (n - len (m !!! k))%Z.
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

Hint Rewrite
  cardinality_empty
  cardinality_add
  cardinality_rm
  cardinality_rm_empty
  cardinality_rm_add
  cardinality_rm_add_empty
  using done : card.

Lemma no_garbage_insert :
  forall n k v i tbl b,
  len tbl = n ->
  no_garbage n tbl ->
  i = indexZ k n ->
  b = tbl !!! i ->
  no_garbage n (<[i:=(k, v) :: b]> tbl).
Proof.
  unfold no_garbage.
  intros n k v i tbl b H1 H2 H3 H4.
  intros i' k' v' H5 H6.
  list in H5.
  destruct (decide (i = i')).
  { subst i. list in H6.
    simpl in *.
    rewrite elem_of_cons in H6.
    destruct H6 as [H6 | H6].
    - injection H6. intros. by subst.
    - subst. eauto. }
  { list in H6. eauto. }
Qed.

Ltac case_bucket k n i :=
  destruct (decide (indexZ k n = i)).

Lemma valid_buckets_insert :
  forall i n tbl k v b m,
    n = len tbl ->
    0 < n ->
    i = indexZ k n ->
    b = tbl !!! i ->
    valid_buckets n tbl m ->
    valid_buckets n (<[i:=(k, v) :: b]> tbl)
      (_add m k v).
Proof.
  intros i n tbl k v b m ???? H5.
  intros i' b' k' ? ?.
  (* The updated map as described in the postcondition
     accurately models the updated hash table. *)
  unfold _add. destruct (decide (k = k')).
  + (* When we apply the updated map with the key we pass as
         argument. *)
    subst k'. hmap.
    subst. list. simpl. filter. simpl. f_equal.
    eauto with subst.
  + hmap. case_bucket k n i'; subst;
      list; simpl; filter; eauto.
Qed.

Ltac destructHashtblArray H :=
  iDestruct H as "(%vs & %tbl & % & Harray & (Htbl & % & % & % & %))".

Section spatial.
Variable V' : val -> V -> iProp.
Notation HashtblArray := (HashtblArray V') (only parsing).

Lemma add'_spec h m _k k _v v :
     {{{ HashtblArray h m ∗ K' _k k ∗ V' _v v }}}
       hashtbl٠add' h _k _v
     {{{ RET (); HashtblArray h (_add m k v)}}}.
Proof.
  iIntros "%ϕ (S & K & V) Hϕ".
  wp_rec.
  destructHashtblArray "S".
  iPoseProof (Tbl_len V' vs tbl with "Htbl") as "[Htbl %]".
  wp_apply+ (array٠size𑁒spec with "Harray") as "Harray".
  wp_pures.
  wp_apply+ (hashtbl٠index_spec with "[$K]").
  { iPureIntro. lia. }
  iIntros "% [? %]".
  wp_pures. wp_apply+ (array٠get𑁒spec with "[Harray]") as "[% Harray]".
  { iFrame. iPureIntro. intros.
    rewrite list_lookup_alt.
    split; auto. }
  iSteps. iModIntro.
  wp_apply+ (array٠set𑁒spec with "Harray") as "Harray".
  iApply "Hϕ". iFrame.
  iExists (<[r:=(k, v) :: tbl !!! r]> tbl), _.
  iPack; list; eauto with lia.
  - iApply (insert_Tbl with "[//] [//] [$] [$] [$] [$] [$] [$] [$]").
  - apply no_garbage_insert; eauto. subst. rewrite H3. by list.
  - apply valid_buckets_insert; auto with lia.
    subst. by rewrite H3.
Qed.
End spatial.
End Hashtbl.
Notation destroy_if b S := (if b : bool then emp else S)%I.

Definition Pair {V} (V' : val -> V -> iProp) (_e : val * val) e : iProp :=
  ∃ k v, let (_k, _v) := _e in
         ⌜ e = (k, v) ⌝ ∗ K' _k k ∗ V' _v v.

Opaque reverse.
Hint Rewrite @reverse_cons : clist.

Notation to_wp expr Q :=
  (∀ ϕ, ▷ (Q -∗ ϕ ()%V) -∗ WP expr {{ v, ϕ v }})%I (only parsing).

Notation to_pure Q :=
  (∀ ϕ, (Q -∗ ϕ) -∗ ϕ)%I (only parsing).

Section ITERATION.

(* The program type of produced elements.  This is typically just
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

(* The type of container we are iterating over, parameterized by the
   type of elements. *)
Variable C : Type -> Type.

Variable permitted : list A -> Prop.
Variable complete : list A -> Prop.

(* The empty container. *)
Variable empty : C B.
(* Adding a new variable to the container. *)
Variable add : B -> C B -> C B.
(* The initial value of the container. *)
Variable init : C A.
(* Ownership of the collection to begin iteration *)
Variable elements : C A -> iProp.
(* Ownership of the collection after elements have been consumed. *)
Variable elements' : C B -> iProp.
(* Ownership of produced elements.  *)
Variable E : _A -> A -> iProp.
(* Ownership of consumed elements. *)
Variable E' : _A -> B -> iProp.
(* The relation between the produced and consumed element *)
Variable step : A -> B -> Prop.

Definition _ITER (body : _A -> iProp -> iProp) (loop : iProp -> iProp)
  :=
  (∀ inv,
  □ (∀ h1 h2 _x x c,
     E _x x -∗
     inv h1 c -∗
     ⌜ h2 = h1 ++ {[x]} ⌝ -∗
     ⌜ permitted h2 ⌝ -∗
     body _x (∃ y, inv h2 (add y c) ∗ E' _x y ∗ ⌜ step x y ⌝)) -∗
  inv [] empty -∗
  ⌜ permitted [] ⌝ -∗
  elements init -∗
  loop (∃ h c', ⌜ complete h ⌝ ∗ inv h c' ∗ elements' c')).

Definition ITER_LOGICAL := _ITER (λ _ Q, to_pure Q) (λ Q, to_pure Q).

(* The loop body *)
Variable body : _A -> expr.
(* The loop expression *)
Variable loop : expr.

Definition ITER :=
  _ITER (λ x Q, to_wp (body x) Q) (λ Q, to_wp loop Q).

End ITERATION.

Definition ITER_SEQ_REV
  {_A A B} seq :=
  @ITER _A A B (@list)
    (λ h, h `prefix_of` reverse seq)
    (λ h, h = reverse seq)
    [] cons seq.

Ltac unfold_iter :=
  unfold ITER_SEQ_REV, ITER, _ITER.

Ltac intro_iter :=
  unfold_iter;
  clear_noise;
  iIntros "%inv #Hstep Hinv _ Helts %ϕ ?".

Notation lens A := (val -> A -> iProp).

Lemma bucket_iter_right_spec {V1 V2}
   (V' : lens V1) (V'' : lens V2) Q (_b : val) b (f : val) :
  ITER_SEQ_REV b
    (Bucket V' _b)
    (Bucket V'' _b)
    (Pair V') (Pair V'') Q
    (λ x, let (_k, _v) := x in f _k _v)
    (hashtbl٠bucket_iter_right _b f).
Proof.
  intro_iter.
  iInduction b as [|[k v] b] "Ih" forall (_b ϕ);
    simpl in *; wp_rec; subst.
  - iDestruct "Helts" as "%". subst. iSteps.
  - iDestruct "Helts" as
      "(% & % & % & % & % & ? & ? & ? & ? & K & V & Hb)".
  subst. iStep 11. wp_load. wp_apply ("Ih" with "[] [$] [$]").
    + iIntros "!>* ? ? % % % ?".
      wp_apply ("Hstep" with "[$] [$] [//] [] [$]").
      { iPureIntro. list.
        by apply prefix_app_r. }
    + iIntros "(% & % & -> & ? & ?)". do 2 wp_load.
      remember (_k, _v) as x.
      assert (A: f _k _v = let (_k, _v) := x in f _k _v).
      { by subst. } rewrite A.
      rewrite reverse_cons.
      wp_apply ("Hstep" with "[K V] [$] [] []");
        subst x; iSteps; auto.
Qed.

Lemma bucket_iter_right_spec_persistent {V}
  (V' : lens V) (_b : val) b (f : val) :
  ITER_SEQ_REV b
    (Bucket V' _b)
    (λ _, Bucket V' _b b)%I
    (Pair V') (Pair V') eq
    (λ x, let (_k, _v) := x in f _k _v)
    (hashtbl٠bucket_iter_right _b f).
Proof.
  intro_iter.
  wp_apply
    ((bucket_iter_right_spec V' V' eq _ b _
        (λ h c, inv h c ∗ ⌜ c = reverse h ⌝ )%I)
    with "[] [$Hinv //] [] [$]").
  - iIntros "!>%%%_x %x % ? [? ->] -> % % ?".
    destruct x as [k v]. destruct _x.
    wp_apply ("Hstep" with "[$] [$] [//] [//]").
     rewrite reverse_app. iSteps.
  - iPureIntro. apply prefix_nil.
  - iIntros "(% & % & -> & [? ->] & ?)".
    rewrite reverse_involutive.
    iSteps.
Qed.

Definition ITER_SEQ_REV_LOGICAL {_A A B} seq :=
  @ITER_LOGICAL _A A B (@list)
    (λ h, h `prefix_of` reverse seq)
    (λ h, h = reverse seq)
    [] cons seq.

Lemma bucket_iter_right_logical {V1 V2}
  (V' : lens V1) (V'' : lens V2) Q _b b :
  ITER_SEQ_REV_LOGICAL b
  (Bucket V' _b)
  (Bucket V'' _b)%I
  (Pair V') (Pair V'') Q.
Proof.
  intro_iter.
  iInduction b as [|[k v] b Ih]forall (_b); first iSteps.
  iDestruct "Helts" as
      "(% & % & % & % & % & ? & ? & ? & ? & K & V & Hb)".
  rewrite reverse_cons.
  iApply ("Ih" with "[] [$] [$]").
  - iIntros "!> **".
    iApply ("Hstep" with "[$] [$] [//] [] [$]").
    iPureIntro.  by apply prefix_app_r.
  - iIntros "(% & % & -> & ? & ?)".
    iApply ("Hstep" with "[K V] [$] [//] []").
    + Unshelve. 2: apply (_k, _v). 2: apply (k, v). iSteps.
    + done.
    + iIntros "(%y & ? & (% & % & -> & ? & ?) & _)".
      iStep. iFrame. iSteps.
Qed.

Context `{∀ _k k, Persistent (K' _k k)}.

Lemma bucket_to_val {V} `{Inhabited V} (V' : lens V) _b b :
  Bucket V' _b b ⊢
  ∃ b', Bucket Primitives.Val _b b' ∗
  ⌜ fst <$> b' = fst <$> b ⌝ ∗
  [∗ list] i ↦ v ∈ b, V' (b' !!! i).2 v.2.
Proof.
  iIntros.
  iApply
    (bucket_iter_right_logical
       V' Primitives.Val (λ x y, x.1 = y.1) _b b
       (λ h c,
         ⌜ fst <$> c = fst <$> reverse h⌝ ∗
         [∗ list] i ↦ v ∈ reverse h, V' (c !!! i).2 v.2)%I with
     "[] [] [] [$]").
  - iIntros "!> %% %_x %x". destruct _x as [_k _v], x as [k v].
    iIntros "% (%k' & %v' & %E & #K & V) (% & ?) **".
    injection E as E. subst k' v'.
    iStep. iExists (k, _v).
    subst. simpl.
    rewrite reverse_app. rewrite fmap_app.
    rewrite reverse_singleton.
    iSteps. iPureIntro; by f_equal.
  - rewrite reverse_nil. iSteps.
  - iPureIntro. apply prefix_nil.
  - iIntros "(% & % & -> & (%Hrev & ?) & ?)".
    rewrite reverse_involutive in Hrev *.
    iSteps.
Qed.

Definition complete_key (k : K) (xs : hmap) (history : list (K * V)) :=
  fmap snd (filter_key k history) = reverse (xs !!! k).

Definition complete xs h := ∀ k, complete_key k xs h.

Definition permitted (xs : hmap) history :=
    ∀ k, fmap snd (filter_key k history) `prefix_of` (reverse (xs !!! k)).

Definition ITER_MAP_REV m elements destructive body loop :=
  HITER [] elements Pair
    (permitted m)
    (complete m)
    destructive
    body
    loop.

Definition inv_array_reached n m :=
  λ h (i : Z),
         (forall k,
             indexZ k n < i → complete_key k m h).

Definition inv_array_unreached n (m : hmap) :=
  λ (h : list (K * V)) (i : Z),
    (forall k v,
        indexZ k n >= i → (k, v) ∉ h).

Definition inv_array (destructive : bool) inv arr (l : list val) tbl m (_ : Z) i : iProp :=
  ∃ h, inv h ∗
         array_model arr (DfracOwn 1) l ∗
         Tbl (drop i l) (drop i tbl) ∗
         ⌜ inv_array_reached (len l) m h i ⌝ ∗
         ⌜ inv_array_unreached (len l) m h i ⌝.

Definition inv_bucket m h inv b : iProp :=
  ∀ h', ⌜ h' = h ++ b ⌝ -∗
    inv h' ∗ ⌜ permitted m h' ⌝.

Lemma prefix_map :
  forall A B (l1 : list A) (l2 : list A) (f : A -> B),
    l1 `prefix_of` l2 →
    map f l1 `prefix_of` map f l2.
Proof.
  intros ????? [??].
  eexists.
  rewrite <- map_app.
  by f_equal.
Qed.

Lemma prefix_filter :
  forall (l1 : bucket) (l2 : bucket) k,
    l1 `prefix_of` l2 →
    filter_key k l1 `prefix_of` filter_key k l2.
Proof.
  induction l1 as [|h t Ih];
    intros l2 k [l3 H1]. apply prefix_nil.
  rewrite H1.
  rewrite filter_cons. simpl.
  case_decide.
  + rewrite filter_cons_True; auto.
    apply prefix_cons. apply Ih.
    by apply prefix_app_r.
  + rewrite filter_cons_False; auto.
    apply Ih. by apply prefix_app_r.
Qed.

Lemma permitted_add_next :
  ∀ n k v b tbl i m h h' h'',
    valid i tbl →
    b = tbl !!! i →
    (forall k', indexZ k' n >= i → filter_key k' h = []) →
    valid_buckets n tbl m →
    no_garbage n tbl →
    h' ++ {[(k, v)]} = h'' →
    h'' `prefix_of` reverse b →
    permitted m (h ++ h') →
    permitted m (h ++ h' ++ [(k, v)]).
Proof.
  intros n k v b l i m h h' h''
    HvalidI Hb Hfilterk'
    Hvalid Hgarbage Hh' Hprefix Hpermitted k'.
    assert (A1: (k, v) ∈ (l !!! i)).
  { apply elem_of_reverse.
    apply elem_of_prefix with (l1:= h''); subst; auto.
    apply elem_of_app. right.
    by apply list_elem_of_singleton. }
  assert (A2 : indexZ k n = i).
  { apply Hgarbage with v; auto. }
  destruct (decide (indexZ k' n = i)) as [E | E].
  { rewrite filter_app. rewrite fmap_app.
    rewrite filter_app.
    rewrite Hfilterk'; try lia.
    list. rewrite <- filter_app.
    unfold valid_buckets in *.
    erewrite Hvalid; auto.
    rewrite- fmap_reverse.
    rewrite <- filter_reverse.
    apply prefix_map.
    apply prefix_filter.
    subst. by rewrite E. }
  { rewrite app_assoc. rewrite filter_app.
    rewrite filter_cons_False.
    - intros ?. by subst.
    - list. apply Hpermitted. }
Qed.

Lemma permitted_start_next :
  ∀ n j h m,
  (∀ k v, indexZ k n >= j → (k, v) ∉ h) →
  (∀ k, indexZ k n < j → complete_key k m h) →
  permitted m h.
Proof.
  intros n j h m H1 H2 k.
  destruct (decide (indexZ k n < j)).
  + by rewrite H2.
  + assert (Hempty: filter_key k h = []).
    { apply filter_key_nin. intros. auto with lia. }
    rewrite Hempty. apply prefix_nil.
Qed.

Lemma inv_array_reached_preserve :
  ∀ tbl n m h j j' b,
    j' = (j + 1)%Z ->
    valid j tbl ->
    no_garbage n tbl ->
    valid_buckets n tbl m ->
    inv_array_reached n m h j ->
    inv_array_unreached n m h j ->
    b = (tbl !!! j) ->
    inv_array_reached n m (h ++ reverse b) j'.
Proof.
  unfold inv_array,
    inv_array_unreached, inv_array_reached.
  intros tbl n m h j j' b
    ?? NG Hvalid Hcomplete Hunreached **.
  unfold complete_key.
  rewrite filter_app.
  set (i':=indexZ k n).
  destruct (decide (i' = j)); subst.
  { rewrite filter_key_nin; auto with lia.
    simpl. rewrite filter_reverse.
    rewrite fmap_reverse. f_equal.
    erewrite Hvalid; auto. }
  { erewrite filter_key_nin with (b:=reverse _).
    - list. apply Hcomplete. lia.
    - intros v. rewrite elem_of_reverse.
      intro Hnin. apply NG in Hnin; lia. }
Qed.

Hint Resolve not_elem_of_nil : rlist.
Ltac rlist := auto with rlist.

Hint Rewrite
  @list_lookup_alt : clist.

(* Tactic stolen from marble :| *)
Ltac pack :=
  repeat match goal with
  | |- ∀ x, _ =>
      intro
  | |- _ ∧ _ =>
      split
  | |- ∃ x, _ =>
      eexists
  end.

Lemma iter_aux_spec (arr f : val) (m : hmap) :
  ITER_MAP_REV m
    (HashtblArray arr m)
    true
    (λ x, let (k, v) := x in f k v)
    (hashtbl٠iter_aux arr f).
Proof.
  intro_iter. iIntros "Hinv Helts %ϕ Hϕ".
  wp_rec. wp_pures.
  destructHashtblArray "Helts".
  wp_apply+ (array٠size𑁒spec with "Harray") as "Harray".
  iPoseProof (Tbl_len vs tbl with "Htbl") as "[Htbl %]".
  wp_apply+ (for𑁒spec (inv_array true inv arr vs tbl m) 0 (len vs) with "[Hinv Harray Htbl]"). 1: lia. iSplit.
  (* The invariant holds at the start of iteration *)
  + iStep 4. iSplit; iPureIntro.
    { intros ?**; rlist. pose (hash_nonneg k). lia. }
    { intros ?**. apply not_elem_of_nil. }
  + iIntros "!> % % % %".
    iIntros "(%h & Hinv & Harray & Htbl & (% & %Hunreached))".
    wp_pures. wp_apply+ (array٠get𑁒spec with "[Harray]").
    { iFrame. iIntros. rewrite list_lookup_alt. by list. }
    iIntros "(% & Harray)".
    (* When applying the spec for [bucket_iter_right], we must prove:
       - The correctness of the nested triple.  This is a persistent
         statement meaning that it does not require any resources
       - The precondition of the triple.  This requires assertion [Hinv], the loop invariant.
       - The post condition of the function.  This requires assertion
         [Harray], the ownership of the array. *)
    (* We apply [bucket_iter_right_spec] with the model of the bucket
       we are iterating over and the proper invariant. *)
    assert (Hi:i = ⁺δ). { lia. }
    iDestruct (Tbl_remove  i (Z.to_nat i) vs tbl with "[//] [] [] [Htbl]") as "[Htbl ?]".
    { iPureIntro. lia. }
    { iPureIntro. lia. }
    { by rewrite Hi. }
    wp_apply (bucket_iter_right_spec true (vs !!! i)
              (tbl !!! i) f
              (inv_bucket m h inv)
             with "[] [Hinv] [$]") as "(% & -> & ? & _)"; try done.
    (* The correctness of the triple *)
    { iIntros "!> %b % Hinv % %x ?% <- %% ?".
      iDestruct ("Hinv" with "[%//]")
        as "[Hinv %]". destruct x.
      wp_apply ("Hstep" with "[$] [$] [] [//]"); list.
      + iPureIntro. apply prefix_nil.
      + iPureIntro.
        eapply permitted_add_next; eauto; first lia.
        intros. apply filter_key_nin. intros.
        apply Hunreached. rewrite H3. subst.
        by length.
      + iIntros. iStep. unfold inv_bucket.
        iSplit; auto. iSteps.
        iPureIntro.
        eapply permitted_add_next; eauto.
        { lia. }
        intros. apply filter_key_nin.
        intros. apply Hunreached.
        rewrite H3. subst. lia. }
    (* The precondition of [bucket_iter_right] *)
    { iSteps. list. iSteps.
      iPureIntro. eapply permitted_start_next; eauto. }
    (* The invariant is maintained while iterating over each bucket. *)
    { assert (Hi' : i + 1 = ⁺(S δ)); first lia.
      rewrite Hi'. iStep 5; iPureIntro; split.
      - rewrite H3.
        eapply inv_array_reached_preserve;
          eauto with f_equal; try lia; subst; auto; by rewrite <- H3.
      - intros ?**. rewrite not_elem_of_app. split.
        + apply Hunreached. lia.
        + rewrite elem_of_reverse.
          intros Hnin. subst.
          apply H1 in Hnin; try lia.
          length in *. rewrite <- H3 in Hnin. lia. }
  (* The post condition holds after iteration is complete. *)
  + iIntros "(%h & ? & ? & ? & %)". iStep.
    iFrame. iPureIntro. intro. apply H4. lia.
Qed.

Lemma iter_rev_spec_destructive h (f : val) m :
  ITER_MAP_REV m
    (Hashtbl h m)
    true
    (λ x, let (k, v) := x in f k v)
    (hashtbl٠iter_rev h f).
Proof.
  unfold ITER_MAP_REV. unfold_iter.
  iIntros "%inv #Hstep !>".
  iIntros "Hinv (%lh & %arr & %card & %H1 & ? & S & ? & ?) **".
  subst h. wp_rec.
  wp_load.
  wp_apply+ (iter_aux_spec with "[] [Hinv] [S]"); done.
Qed.

(* Invariant for [resize] *)
Definition resize_inv new_arr (h : list (K * V)) : iProp :=
  ∃ m,
    HashtblArray new_arr m ∗
      ⌜ ∀ k, map snd (filter_key k h) = reverse (m !!! k) ⌝.

Ltac eq_decide v1 v2 := destruct (decide (v1 = v2)).

Lemma resize_inv_step :
  forall k v k' (l : list (K * V)) b x,
    (∀ k, map snd (filter_key k b) = reverse (x !!! k)) ->
    l = (filter_key k' (b ++ [(k, v)])) ->
    map snd l = reverse (_add x k v !!! k').
Proof.
  intros k v k' l **.
  subst l.
  rewrite filter_app.
  eq_decide k k'.
  { subst. rewrite add_lookup_eq.
    rewrite reverse_cons.
    rewrite map_app. filter. simpl. by f_equal. }
  { rewrite add_lookup_neq; auto. filter. by list. }
Qed.

Ltac destructHashtbl H :=
  set (x := ("(%lh & %arr & %card & %H1 & H2 & " ++ H ++ " & H3 & %)")%string);
  iDestruct H as x;
  destructHashtblArray H.

Lemma hashtbl_extensionality h m1 m2 :
  ⌜∀ k, m1 !!! k = m2 !!! k⌝ -∗
  Hashtbl h m1 -∗
  Hashtbl h m2.
Proof.
  iIntros "%Helts S".
  destructHashtbl "S".
  unfold Hashtbl. iPack; eauto; iFrame.
  iPack. 1: apply H0. all: eauto.
  + unfold valid_buckets. intros.
    rewrite <- Helts. eauto.
  + by erewrite cardinality_extensionality.
Qed.

Lemma reverse_injective :
  forall A (l1 : list A) (l2 : list A),
    reverse l1 = reverse l2 ->
    l1 = l2.
Proof.
  intros.
  rewrite <- reverse_involutive.
  rewrite <- reverse_involutive with (l:=l1).
  auto with f_equal.
Qed.

Lemma replicate_model (n : Z) :
  True -∗
          Tbl (replicate n (§Nil)%V) (replicate n []).
Proof.
Admitted.

Lemma resize_spec (h : val) m :
  {{{ Hashtbl h m }}}
    hashtbl٠resize h
  {{{ RET (); Hashtbl h m }}}.
Proof.
  intro ϕ.
  iIntros "S Hϕ".
  wp_rec. destructHashtbl "S".
  subst h. wp_load.
  wp_apply (array٠size𑁒spec with "[Harray //]").
  iPoseProof (Tbl_len vs tbl with "Htbl") as "[Htbl %]".
  iIntros "Harray". wp_pures. wp_apply (array٠make_spec).
  { iPureIntro. lia. }
  iIntros "%new_arr Hnew". wp_pures.
  wp_load.
  assert (Hlen: n = len vs). { lia. }
  remember (fun: "k" "v" => hashtbl٠add' new_arr "k" "v")%V as f.
  wp_apply (iter_aux_spec _ f m (resize_inv new_arr) with
               "[] [$Hnew] [Harray $Htbl]");
    try done.
  - iIntros "!> %% (% & ? & %) %_e %e".
    subst f.
    destruct _e, e.
    iIntros "(% & % & %Helt & ? & ?) % <- % % ?".
    injection Helt as ??. subst.
    wp_pures.
    wp_apply+ (add'_spec with "[$]").
    iIntros. iStep.
    iFrame.
    iPureIntro. intros. eapply resize_inv_step; subst; eauto.
  - iPack; try iFrame.
    1: by iApply replicate_model.
    4: eauto. (* Try to find a way around this. *)
    all: eauto.
    + length. lia.
    + intros ????. do 2 list in *. intro Helem.
      by apply not_elem_of_nil in Helem.
    + intros ?**. do 2 list in *. erewrite lookup_total_empty.
      by subst.
    + intros. filter.
      by rewrite lookup_total_empty.
  - subst n. iSteps.
    { by rewrite- Hlen. }
    iPureIntro. erewrite <- H4; eauto. by rewrite Hlen.
  - iIntros "(% & (%Hcomplete & (%m' & ? & %) & _))".
    iStep 3. wp_store. iStep. iModIntro.
    assert (A : ∀ k, m !!! k = m' !!! k).
    { intro k. apply reverse_injective.
      by rewrite <- Hcomplete. }
    iApply (hashtbl_extensionality _ m' m); auto.
    do 2 iStep. iFrame. by erewrite cardinality_extensionality.
Qed.

Axiom hashtbl٠eq_spec : ∀ _k1 k1 _k2 k2,
  {{{ K' _k1 k1 ∗ K' _k2 k2 }}}
    hashtbl٠eq _k1 _k2
  {{{ b, RET #b; K' _k1 k1 ∗
                 K' _k2 k2 ∗
                 ⌜ b = true ↔ k1 = k2 ⌝ }}}.

Fixpoint find_assoc (b : bucket) (k : K) :=
  match b with
  |[] => inhabitant
  |h :: t =>
     let (k', v) := h in
     if decide (k' = k)
     then v
     else find_assoc t k
  end.

Lemma hashtbl٠find_bucket_spec _b b _k k
  `{∀ _v v, Persistent (V' _v v)} :
  {{{ Bucket _b b ∗ K' _k k }}}
    hashtbl٠find_bucket _b _k
  {{{ _v, RET _v; Bucket _b b ∗
         V' _v (find_assoc b k) ∗
         ⌜ filter_key k b ≠ [] ⌝ }}}.
Proof.
  iIntros "%ϕ [H K] Hϕ".
  iInduction b as [|[k' v'] t Ih]
                    forall (_b); wp_rec.
  - simpl. iDestruct "H" as "->".
    wp_pures. wp_apply diverge.diverge𑁒spec.
  - simpl.
    iDestruct "H" as
      "(% & % & % & % & -> & ? & ? & ? & ? & K'' & #V' & ?)".
  iSteps. iModIntro.
  wp_apply (hashtbl٠eq_spec with "[K'' K]").
  { iFrame "K K''". }
  iIntros "% (? & ? & %Heq)".
  destruct b.
    + wp_pures. wp_load. iModIntro. iApply "Hϕ".
      iFrame. iSplit. 1: iSteps.
      rewrite decide_True. { tauto. }
      rewrite decide_True. { tauto. }
      iFrame "V'". done.
    + wp_load.
      iApply ("Ih" with "[$] [$]").
      iIntros "!> % (? & V & %)". iStep.
      rewrite decide_False. by rewrite- Heq.
      iFrame "V". iSteps. destruct decide; done.
Qed.

Lemma seq_get_lookup (m : hmap) k:
  hashtbl٠__seq_get m k = m !!! k.
Proof.
  unfold hashtbl٠__seq_get. simpl in *.
  case_decide; auto.
  rewrite lookup_total_alt. by rewrite H.
Qed.

Lemma find_assoc_spec k b :
  ∀ b', b' = (filter_key k b) ->
  find_assoc b k = (map snd b') !!! 0.
Proof.
  intros. induction b as [|[k' v] t Ih].
  - by subst.
  - simpl. case_decide.
    + subst. by filter.
    + apply Ih; auto. subst. by filter.
Qed.

End spec'.

Global Instance hashtbl٠T٠٠inst : hashtbl٠T٠٠sig :=
  { hashtbl٠T := λ _ _ _ _ v K' V' m, Hashtbl K' V' v m }.

Global Instance hashtbl٠_create٠٠inst : hashtbl٠_create٠٠sig :=
  { hashtbl٠_create := hashtbl٠create }.

#[refine] Global Instance hashtbl٠_create_spec٠٠inst : hashtbl٠_create_spec٠٠sig := { }.
Proof.
  simpl. intros.
  iIntros "(-> & %) Hϕ".
  wp_rec. wp_apply+ array٠make_spec; eauto.
  { iPureIntro. lia. }
  iIntros "%t A".
  wp_block l.
  iApply "Hϕ".
  iUnfold Hashtbl. iModIntro. iSplit. 1: auto.
  iExists l. do 2 iStep.
  unfold HashtblArray.
  iFrame. iPack; eauto.
  - by iApply replicate_model.
  - list. lia.
  - unfold no_garbage. intros ???? H3.
      do 2 list in *.
      by apply not_elem_of_nil in H3.
  - intros ?**. do 2 list in *. rewrite lookup_total_empty.
    by subst.
Qed.

Global Instance hashtbl٠_population٠٠inst : hashtbl٠_population٠٠sig :=
  { hashtbl٠_population := hashtbl٠population }.

Ltac destructHashtblArray H :=
  iDestruct H as "(%vs & %tbl & % & Harray & (Htbl & % & % & % & %))".

Ltac destructHashtbl H :=
  set (x := ("(%lh & %arr & %card & %H1 & H2 & " ++ H ++ " & H3 & %)")%string);
  iDestruct H as x;
  destructHashtblArray H.
#[refine] Global Instance hashtbl٠_population_spec٠٠inst : hashtbl٠_population_spec٠٠sig := { }.
Proof.
  simpl. intros V K IhV IhK **.
  iIntros "S Hϕ".
  destructHashtbl "S".
  wp_rec. subst _h. wp_load. iModIntro.
  iSpecialize ("Hϕ" $! #card). iApply "Hϕ".
  iFrame. iPack. 5: eauto. all: eauto.
  by subst.
Qed.

Lemma hashtbl٠inc_pop_spec K V `{Ik:Inhabited K} `{Iv:Inhabited V}
  (K' : val -> K -> iProp)
  (V' : val -> V -> iProp)
  h ℓ (arr : val) m (card : Z) :
  {{{ ⌜ h = #ℓ ⌝ ∗ ℓ.[size] ↦ #card ∗ ℓ.[buckets] ↦ arr ∗
        HashtblArray K' V' arr m ∗
        ⌜ card = hashtbl٠cardinality m - 1 ⌝ }}}
    hashtbl٠inc_pop h
   {{{ RET (); Hashtbl K' V' h m }}}.
Proof.
  iIntros "%ϕ (% & pop & buck & S & %) ?".
  wp_rec. subst h. wp_load. wp_store.
  wp_apply+ ((hashtbl٠_population_spec) with "[$S $pop $buck]")
    as "%c (S & %)".
  { iSplit; auto. iPureIntro.
    unfold hashtbl٠cardinality in *.
    simpl in *. lia. }
  Unshelve. 2, 3: eauto.
  subst card. clear arr.
  destructHashtbl "S".
  rewrite H1. wp_load.
  wp_apply (array٠size𑁒spec with "[$Harray]") as "Harray".
  subst c. wp_pures. destruct bool_decide; wp_pures.
  2: iSteps. unfold Hashtbl.
  wp_apply (resize_spec with "[H2 H3 $Harray $Htbl]"); iSteps.
Qed.

Global Instance hashtbl٠_add٠٠inst : hashtbl٠_add٠٠sig :=
  { hashtbl٠_add := hashtbl٠add }.

#[refine] Global Instance hashtbl٠_add_spec٠٠inst :
  hashtbl٠_add_spec٠٠sig := { }.
Proof.
  simpl.
  intros. iIntros "(S & K & V) Hϕ".
  iDestruct "S" as
    "(% & % & % & -> & Harr & S & Hsize & %)".
  wp_rec. wp_pures. wp_load.
  wp_apply+ (add'_spec with "[$S $K $V]").
  iIntros "S". wp_pures.
  wp_apply+ ((hashtbl٠inc_pop_spec) with "[$Harr $Hsize S]").
  { iSteps. pose (cardinality_add K' V') as Hc.
    unfold hashtbl٠cardinality in *.
    simpl in *. iPureIntro. rewrite (Hc h c); lia.
     }
  iIntros. iApply "Hϕ".
  iFrame. unfold Primitives.Val.
  iExists _, _.
  by rewrite seq_get_lookup.
Qed.

Global Instance hashtbl٠_find٠٠inst : hashtbl٠_find٠٠sig :=
  { hashtbl٠_find := hashtbl٠find }.

#[refine] Global Instance hashtbl٠_find_spec٠٠inst : hashtbl٠_find_spec٠٠sig := { }.
Proof.
  simpl. intros ?? IhK IhV.
  intros.
  iIntros "[H #K] Hϕ".
  destructHashtbl "H".
  wp_rec. subst _h. wp_load.
  wp_pures.
  wp_apply (array٠size𑁒spec with "[$Harray]") as "Harray".
  iPoseProof (Tbl_len with "Htbl") as "[Htbl %Hlen]".
  wp_apply+ (hashtbl٠index_spec K' V' with "[$K]").
  { iPureIntro. lia. }
  iIntros "% [_%]".
  wp_apply+ (array٠get𑁒spec with "[Harray]") as "[% Harray]".
  { iFrame. iPureIntro. intros.
    by rewrite list_lookup_alt. }
  wp_pures.
  iDestruct (Tbl_peek with "[$] [//] [//]") as "[? Htbl']".
  wp_apply (hashtbl٠find_bucket_spec K' V' (vs !!! r) (tbl !!! r) with "[$]"). iIntros "% (Hb & ? & %)".
  iStep. iFrame "K". rewrite seq_get_lookup; auto.
  erewrite find_assoc_spec; eauto. iFrame.
  erewrite H6. iFrame. iSplit; iSteps.
  1, 2: rewrite Hlen; by subst.
  all: subst r n; rewrite <- Hlen in *; eauto.
  unfold gospelstdlib_proof.Proofs.lengthZ.
  rewrite List.length_map. iPureIntro.
  destruct filter; done.
Qed.

Global Instance hashtbl٠_iter_rev٠٠inst : hashtbl٠_iter_rev٠٠sig :=
  { hashtbl٠_iter_rev := hashtbl٠iter_rev }.

Context {K V : Type}.
Context `{IhK: Inhabited K, IhV: Inhabited V}.
Variable K' : val -> K -> iProp.
Context `{∀ _k k, Persistent (K' _k k)}.
Variable V' : val -> V -> iProp.

Notation bmap := (gmap K (list (borrow V))) (only parsing).

Notation Borrow_list b := ([∗ list] v ∈ b, Borrow V' (value v) v)%I (only parsing).

Definition BorrowHashtbl (h : val) (m : bmap) : iProp :=
  ∃ m', Hashtbl K' Primitives.Val h m' ∗
          ⌜ ∀ k, m' !!! k = fmap value (m !!! k)⌝ ∗
          [∗ map] b ∈ m,
         Borrow_list b.

Global Instance Val_persistent :
  Persistent (∀ _v v, Primitives.Val _v v).
Proof.
  unfold Persistent. iIntros.
  by iModIntro.
Qed.

Lemma borrow_find_spec :
  ∀ _h h _k k,
    {{{ BorrowHashtbl _h h ∗ K' _k k }}}
      hashtbl٠find _h _k
    {{{ _v, RET _v; BorrowHashtbl _h h ∗ ⌜ _v = value ((h !!! k) !!! 0) ⌝ }}}.
Proof.
  simpl.
  intros. iIntros "((% & H & %Hv & ?) & #K') ?".
  wp_apply (hashtbl٠_find_spec (K:=K) (V:=val) with "[H K']"); simpl; auto; eauto with typeclass_instances.
  iIntros "% (? & ? & %Hget & %Hlen)".
  iStep. rewrite seq_get_lookup in Hget Hlen; eauto.
  iFrame. iSplit; auto.
  specialize Hv with k.
  subst _v. rewrite Hv.
  rewrite <- list_lookup_total_fmap; eauto.
  rewrite Hv in Hlen. unfold gospelstdlib_proof.Proofs.lengthZ in *.
  rewrite list.length_fmap in Hlen.
  unfold listz.length. split; try lia.
Qed.

Lemma create_borrowable n :
  {{{ ⌜ n > 0 ⌝ }}}
    hashtbl٠create #n
    {{{ _h, RET _h; BorrowHashtbl _h ∅ }}}.
Proof.
  iIntros.
  wp_apply (hashtbl٠_create_spec (K:=K) (V:=val)); simpl; eauto.
  iIntros "%_h [_?]". iStep.
  iFrame. iSplit.
  { iPureIntro. intro. by rewrite lookup_total_empty. }
  { by iApply big_sepM_empty. }
Qed.

Notation cardinality := hashtbl٠cardinality.

(* Lemma population_borrowable _h h : *)
(*   {{{ BorrowHashtbl _h h }}} *)
(*     hashtbl٠_population _h *)
(*   {{{ n, RET #n; BorrowHashtbl _h h ∗ ⌜ n = cardinality h ⌝ }}}. *)
(* Proof. *)
(*   simpl. iIntros "%ϕ (% & H & % & ?) **". *)
(*   wp_apply (hashtbl٠_population_spec (K:=K) (V:=val) with "[H]"). *)
(*   { iFrame. } *)
(*   simpl. iIntros "% [? ->]". iStep. *)
(*   iFrame. iSplit; eauto. iPureIntro. *)
(*   simpl in *. *)
(* Admitted. *)

Lemma add_borrowable _h h _k k _v v :
  {{{ BorrowHashtbl _h h ∗ K' _k k ∗ V' _v v }}}
    hashtbl٠_add _h _k _v
    {{{ RET (); BorrowHashtbl _h (<[k:=Owned _v v :: h !!! k]>h) }}}.
Proof.
  iIntros "%ϕ ((% & H & % & B) & #K & V) ?".
  wp_apply (hashtbl٠_add_spec (K:=K) (V:=val) with "[H]").
  { iFrame. by iFrame "K". }
  simpl. iIntros "(% & % & % & ? & -> & -> & ->)". iStep.
  iFrame. iSplit.
  { iPureIntro. intros k'.
    rewrite seq_get_lookup; eauto.
    destruct (decide (k' = k)).
    { subst k'. do 2 rewrite fin_maps.lookup_total_insert_eq.
      rewrite fmap_cons.
      by f_equal. }
    { do 2 (rewrite fin_maps.lookup_total_insert;
      rewrite decide_False; auto). } }
  { Search big_sepM bi_forall.
    remember (h !! k) as b'.
    destruct b'.
    - iApply (big_sepM_insert_override_2 with "[$]"); eauto.
      iIntros. simpl. iFrame.
      rewrite (lookup_total_correct _ _ l); auto.
    - iApply (big_sepM_insert); auto.
      rewrite lookup_total_alt. rewrite- Heqb'.
      iFrame. by simpl. }
Qed.

Lemma split_borrow_list l (i : nat) _v v :
  ⌜ l !! i = Some (Owned _v v) ⌝ -∗
  Borrow_list l -∗
  Borrow_list (<[i:=Borrowed _v]>l) ∗ V' _v v.
Proof.
  iInduction l as [|b l Ih] forall (i); iIntros "%Hi Hb".
  - by rewrite list.lookup_nil in Hi.
  - simpl. destruct i; rewrite list.lookup_cons in Hi.
    + rewrite insert_cons_l; auto. simpl.
      injection Hi as Hi. subst b.
      simpl. iDestruct "Hb" as "[[_?] ?]".
      by iFrame.
    + rewrite insert_cons_r; try lia.
      iSteps. iPureIntro. by rewrite Nat.sub_0_r.
Qed.

Lemma logical_borrow _h h _v v k b (i : nat) :
  BorrowHashtbl _h h -∗
  ⌜ b = (h !!! k) ⌝ -∗
  ⌜ b !! i = Some (Owned _v v) ⌝ -∗
  BorrowHashtbl _h (<[k:=(<[i:=Borrowed _v]>b)]>h) ∗ V' _v v.
Proof.
  iIntros "(% & ? & % & Hb) % %". iFrame.
  assert (Hid: <[k:=b]> (delete k h) = h).
  { apply insert_delete_id.
    remember (h !! k) as l.
    rewrite lookup_total_alt in H1.
    destruct l; simpl in *; rewrite <- Heql in H1; f_equal; auto.
    subst b. simpl in *. by rewrite list.lookup_nil in H2. }
  rewrite-{1} Hid.
  iApply big_sepM_insert in "Hb".
  { by rewrite lookup_delete_eq. }
  iDestruct "Hb" as "[Hl Hb]".
  iDestruct (split_borrow_list b i with "[//] [$]") as "[Hl?]".
  iFrame. iSplit.
 { iPureIntro. intro k'.
   rewrite fin_maps.lookup_total_insert. case_decide; auto.
    subst k'. rewrite list_fmap_insert. simpl.
    rewrite list.list_insert_id.
    rewrite list.list_lookup_fmap.
    - by rewrite H2.
    - by subst. }
  rewrite <- insert_delete_eq.
  iApply (big_sepM_insert (λ k b, Borrow_list b) (delete k h)  with "[$]").
  apply lookup_delete_eq.
Qed.

Lemma logical_return _h h _v v k b (i : nat) :
  b = (h !!! k) →
  b !! i = Some (Borrowed _v) →
  BorrowHashtbl _h h -∗
  V' _v v -∗
  BorrowHashtbl _h (<[k:=(<[i:=Owned _v v]>b)]>h).
Proof.
  iIntros "%Hb %Helt (% & ? & % & Hb) Hv".
  assert (Hid: <[k:=b]> (delete k h) = h).
  { apply insert_delete_id.
    remember (h !! k) as l.
    rewrite lookup_total_alt in Hb.
    destruct l; simpl in *; rewrite <- Heql in Hb; f_equal; auto.
    subst b. simpl in *. by rewrite list.lookup_nil in Helt. }
  rewrite-{1} Hid.
  iApply big_sepM_insert in "Hb".
  { by rewrite lookup_delete_eq. }
  iDestruct "Hb" as "[Hl Hb]".
  iFrame. iSplit.
  { iPureIntro. intro k'.
    rewrite fin_maps.lookup_total_insert. case_decide; auto.
    subst k'. rewrite list_fmap_insert. simpl.
    rewrite list.list_insert_id.
    rewrite list.list_lookup_fmap.
    - by rewrite Helt.
    - by subst. }
  rewrite <- insert_delete_eq.
  iApply (big_sepM_insert (λ k b, Borrow_list b) (delete k h)).
  { apply lookup_delete_eq. }
  iFrame. iApply (big_sepL.big_sepL_insert with "[$]").
  { by eapply list.lookup_lt_Some. }
  by iFrame.
Qed.

Definition model v : V := match v with
  |Owned _ m => m
  |Borrowed _ => inhabitant
end.

Notation models b :=
  ((λ x : K * borrow V,
      let (_, v) := x in model v) <$> b).

Notation values b :=
  ((λ x : K * borrow V,
       let (_, v) := x in value v) <$> b).

Definition Bucket_inv (h : list (K * V)) : iProp :=
  ∃ shallow_b borrow_b _b,
    Bucket K' Primitives.Val _b shallow_b ∗
      Borrow_list (snd <$> borrow_b) ∗
      ⌜ values borrow_b = snd <$> shallow_b ⌝ ∗
      ⌜ models borrow_b = snd <$> h ⌝ ∗
      ⌜ fst <$> shallow_b = fst <$> h ⌝.

Lemma bucket_iter_rev_logical (_b : val) b E E':
  ITER_SEQ_REV_LOGICAL b
    (Bucket K' E _b b)
    (Pair K' E) (∃ b, Bucket K' E' _b b) (Pair K' E').
Proof. iIntros.
  intro_iter. iIntros "Hinv Helts %ϕ ?". iStep.
  iExists _. iSplit; eauto.
  iInduction b as [|[k v] b] "Ih" forall (_b); auto.
    iDestruct "Helts" as
    "(% & % & % & % & % & ? & ? & ? & ? & K & V & Hb)".
  rewrite reverse_cons.
  iApply ("Hstep" with "[Hinv Hb] [K V] [] [//]").
  - iApply ("Ih" with "[] [$] [$]").
    iIntros "!> % % ? % % ? % % %". subst.
    iApply ("Hstep" with "[$] [$] [//] [//] []").
    iPureIntro. by apply prefix_app_r.
  - Unshelve. 2: apply (_k, _v). iSteps.
  - iPureIntro. apply prefix_nil.
  - done.
  - auto.
Qed.

Lemma Borrow_bucket_to_plain (_b : val) (b : list (K * V)) :
  Bucket K' V' _b b -∗
  ∃ shallow_b borrow_b,
    Bucket K' Primitives.Val _b shallow_b ∗
      Borrow_list (snd <$> borrow_b) ∗
      ⌜ values borrow_b = snd <$> shallow_b ⌝ ∗
      ⌜ models borrow_b = snd <$> b ⌝ ∗
      ⌜ fst <$> shallow_b = fst <$> b ⌝.
Proof.
  iIntros "?".
  iDestruct
    (bucket_iter_rev_logical K' V' _b b Bucket_inv) as "Hloop".
  try (iEval (setoid_rewrite bi.sep_emp) in "Hloop").
  iApply ("Hloop" with "[] [] [$]").
  - iIntros "!> %h1 % I %_x %x".
    destruct _x as [_k _v].
    destruct x as [k v].
    iIntros "P%<-%%?". iStep.
    iDestruct "P" as "(% & % & % & -> & ? & ? & ? & ? & ? & ?)".
    iDestruct "I" as "(% & % & % & ? & ? & % & % & %)".
    iExists ((k, _v)::shallow_b), ((k, Owned _v v)::borrow_b), #ℓ.
    iFrame. repeat i
  - admit.
  - admit.
Qed.


Lemma lookup_total_list_map {A B B'} (m : gmap A (list B)) (f : B -> B') :
  ∀ k, (fmap (FMap:=list_fmap) f <$> m) !!! k = f <$> m !!! k.
Proof.
  intro.
  rewrite lookup_total_fmap.
  remember (m !! k) as l. destruct l; auto.
  simpl. rewrite lookup_total_alt. by rewrite <- Heql.
Qed.

Notation fmap_tbl f tbl :=
  ((fmap (FMap:=list_fmap) f) <$> tbl) (only parsing).

Definition inv (h : list (K * val)) : iProp := False.

Lemma Borrow_to_plain (h : val) (m : bmap) :
  BorrowHashtbl h m -∗
  ⌜ ∀ k, Forall available (m !!! k) ⌝ -∗
  Hashtbl K' V' h
    ((fmap (FMap:=list_fmap) model) <$> m).
Proof.
  iIntros "(% & ? & % & ?) %".
Admitted.

Definition fmap_bmap (m : bmap) :=
  ((fmap (FMap:=list_fmap) model) <$> m).

Lemma borrow_iter_spec _h m m' (_f : val) :
  fmap_bmap m = m' →
  (∀ k, Forall available (m !!! k)) →
  ITER_MAP_REV
    K' (Borrow V') m
    (BorrowHashtbl _h m)
    true
    (λ x, let (k, v) := x in _f k v)
    (hashtbl٠iter_rev _h _f).
Proof.
  iIntros "%%% #F". iIntros "!> %ϕ (Hinv & % & ?) ?".
  iPoseProof (Borrow_to_plain with "[$] [//]") as "H".
  wp_apply (iter_rev_spec K' V' _ _ m' inv with "[] [$Hinv H]").
  - iIntros "%_x *!>* ((% & % & KV) & Hinv & -> & %) ?".
    iApply ("F" with "[$KV $Hinv]"); auto.
  - subst. auto.
  - iSteps.
Qed.

End spec.
End Proofs.
