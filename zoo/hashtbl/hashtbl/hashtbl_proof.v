Require Import Gospel.iris.base.
Require Import bucket.
Require Import hashtbl_mli.
Require Export hashtbl__types hashtbl__code.
Require Import stdpp.gmap.
Require Import hmap.
Require Import iteration.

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

Notation to_wp expr Q :=
  (∀ ϕ, ▷ (∀ x, Q x -∗ ϕ x) -∗ WP expr {{ v, ϕ v }})%I (only parsing).

Notation to_pure_wp Q := (∀ ϕ, (Q -∗ ϕ) -∗ ϕ)%I (only parsing).

Module Proofs : hashtbl_mli.Obligations.
Section spec.

Context `{zoo_G : !ZooG Σ}.
Notation iProp := (iProp Σ).

Lemma big_sepL2_length :
∀ {A B : Type} (Φ : nat → A → B → iProp)
  (l1 : list A) (l2 : list B),
  ([∗ list] k↦y1;y2 ∈ l1;l2, Φ k y1 y2)
    ⊢ ⌜len l1 = len l2⌝.
Proof.
  iIntros.
  iPoseProof (big_sepL2_length with "[$]") as "%".
  unfold length. auto.
Qed.

Lemma big_sepL2_insert_acc :
  ∀ {A B : Type} (Φ : Z → A → B → iProp)
  (l1 : list A) (l2 : list B) (i : Z) (x1 : A)
  (x2 : B),
  l1 !! i = Some x1
  → l2 !! i = Some x2
    → ([∗ list] k↦y1;y2 ∈ l1;l2, Φ k y1 y2) ⊢ Φ i x1 x2 ∗
      ∀ (y1 : A) (y2 : B),
        Φ i y1 y2 -∗
        [∗ list] k↦y3;y4 ∈ <[i:=y1]> l1;<[i:=y2]> l2, Φ k y3 y4.
Proof.
  iIntros "* %Hl1 %Hl2 H".
  iPoseProof (big_sepL2_length with "[$]") as "%Hlen".
  iPoseProof
    (big_sepL2_insert_acc Φ l1 l2 (Z.to_nat i) x1 x2) as "Hins";
    unfold lookup, listz_lookup in *;
    case_decide; try done.
  iApply "Hins" in "H".
  unfold insert, listz_insert.
  case_decide; first lia.
  assert (⁺₊i = i). { lia. }
  rewrite H1. iFrame.
Qed.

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

Section spec'.
Context {K : Type}.
Context `{IhK: Inhabited K}.
Variable K' : val -> K -> iProp.

Notation bucket V := (list (K * V)) (only parsing).

Parameter hash : K -> Z.
Notation indexZ k len := (hash k mod len)%Z.

Section Hashtbl.

Context {V : Type}.
Context `{IhV: Inhabited V}.

Notation hmap := (gmap K (list V)).
Notation bucket := (bucket V).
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

Variable V' : val -> V -> iProp.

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

Definition Tbl vs l : iProp :=
  [∗ list] _b;b ∈ vs;l, Bucket _b b.

(* Relates a list of buckets to a finite map of keys to lists of
   values, where [n] is the length of the [tbl].  For every key [k],
   [m !!! k] returns the list of values mapped to [k] in [tbl].
   If [k] is not in [tbl], [m !!! k] returns the empty list. *)

Definition valid_buckets (n : Z) (tbl : list bucket) (m : hmap) : Prop :=
  forall i b k,
    indexZ k n = i ->
    b = filter_key k (tbl !!! i) ->
    m !!! k = b.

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
  iIntros "%Hvalid %Hb Htbl ? ? Hnext ? ? ?".
  iPoseProof (big_sepL2_length with "[$]") as "%Hlen".
  iPoseProof
    (big_sepL2_insert_acc (λ _, Bucket) vs tbl i (vs !!! i) b) as "Hins".
  1, 2: rewrite list_lookup_alt; auto with lia.
  iApply "Hins" in "Htbl". iDestruct "Htbl" as "[Hb Htbl]".
  iApply "Htbl". iSteps.
Qed.

Lemma big_sepL2_lookup_acc :
  ∀ {A B : Type} (Φ : Z → A → B → iProp)
    (l1 : list A) (l2 : list B) (i : Z) (x1 : A)
    (x2 : B),
    l1 !! i = Some x1
    → l2 !! i = Some x2
    → ([∗ list] k↦y1;y2 ∈ l1;l2, Φ k y1 y2) ⊢ Φ i x1 x2 ∗
        (Φ i x1 x2 -∗ [∗ list] k↦y1;y2 ∈ l1;l2, Φ k y1 y2).
Proof.
  iIntros "* %Hl1 %Hl2 ?".
  unfold lookup, listz_lookup in Hl1. case_decide; first done.
  iPoseProof (big_sepL2_lookup_acc with "[$]") as "?"; eauto.
  - unfold lookup, listz_lookup in Hl2. by case_decide.
  - assert (H1: ⁺₊i = i). { lia. } rewrite H1. iFrame.
Qed.

Lemma Tbl_peek _tbl tbl b i :
    Tbl _tbl tbl -∗
    ⌜ b = tbl !!! i ⌝ -∗
    ⌜ valid i _tbl ⌝ -∗
    (Bucket (_tbl !!! i) b ∗
       (Bucket (_tbl !!! i) b -∗ Tbl _tbl tbl)).
Proof.
  unfold Tbl.
  iIntros "Htbl %Hb %Hv". subst b.
  iPoseProof (big_sepL2_length with "[$]") as "%Hlen".
  iApply (big_sepL2_lookup_acc (λ _, Bucket) _ _ i).
  - by rewrite list_lookup_alt.
  - rewrite Hlen in Hv. by rewrite list_lookup_alt.
  - iFrame.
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
  - assert (i = 0). { lia. }
    subst i.
    do 2 rewrite drop_none.
    iPoseProof (big_sepL2_length with "[$]") as "%".
    destruct tbl, _tbl; try (length in *; lia).
    iFrame.
  - assert (Hi: i = i - 1 + 1). { lia. }
    iPoseProof (big_sepL2_length with "[$]") as "%".
    destruct tbl, _tbl; try (list in *; lia).
    do 2 (rewrite lookup_total_cons_ne_0; try lia).
    do 2 (rewrite drop_cons; try lia).
    rewrite{5 6} Hi.
    iApply "Ih"; try (iPureIntro; length in *; lia).
    rewrite{1 2} Hi.
    by do 2 (rewrite drop_cons; try lia).
Qed.

Lemma indexZ_range :
  ∀ A k (l : list A), length l > 0 -> valid (indexZ k (length l)) l.
Proof.
  intros.
  pose (hash_nonneg k).
  lia.
Qed.

Hint Resolve
  indexZ_range : zarith.

Locate zoo.common.list.

Hint Rewrite
  @cardinality_empty
  @cardinality_add
  @cardinality_rm
  @cardinality_rm_empty
  @cardinality_rm_add
  @cardinality_rm_add_empty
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
    subst. list. filter. f_equal.
    eauto with subst.
  + hmap. case_bucket k n i'; subst;
      list; simpl; filter; eauto.
Qed.

Ltac destructHashtblArray H :=
  iDestruct H as "(%vs & %tbl & % & Harray & (Htbl & % & % & % & %))".

Lemma add'_spec h m _k k _v v :
     {{{ HashtblArray h m ∗ K' _k k ∗ V' _v v }}}
       hashtbl٠add' h _k _v
     {{{ RET (); HashtblArray h (_add m k v)}}}.
Proof.
  iIntros "%ϕ (S & K & V) Hϕ".
  wp_rec.
  destructHashtblArray "S".
  iPoseProof (big_sepL2_length with "[$Htbl]") as "%Hlen".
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
  repeat iSplit; try iPureIntro; list; eauto with lia.
  - iApply (insert_Tbl with "[//] [//] [$] [$] [$] [$] [$] [$] [$]").
  - apply no_garbage_insert; eauto. subst. rewrite Hlen. by list.
  - apply valid_buckets_insert; auto with lia.
    subst. by rewrite Hlen.
Qed.

Definition Pair (_e : val * val) e : iProp :=
  ∃ k v, let (_k, _v) := _e in
         ⌜ e = (k, v) ⌝ ∗ K' _k k ∗ V' _v v.

End Hashtbl.

Notation destroy_if b S := (if b : bool then emp else S)%I.
Opaque reverse.
Hint Rewrite @reverse_cons : clist.

Section Iter_proof.

Context {V : Type}.
Context `{Ihv:Inhabited V}.
Variable V' : val -> V -> iProp.

Ltac unfold_iter :=
  unfold PITER, ITER_SEQ, ITER, _ITER.

Ltac intro_iter :=
  unfold_iter;
  iIntros "#Hstep Hinv _ Helts %ϕ ?".

Notation lens A := (val -> A -> iProp).

Lemma bucket_iter_right_spec {V2}
   (V2' : lens V2) (_b : val) b (f : val) inv :
  ITER_SEQ (reverse b)
    (Pair V') (Pair V2')
    (Bucket V' _b b)
    (λ c', Bucket V2' _b (reverse c'))
    (λ x, let (_k, _v) := x in f _k _v)
    (hashtbl٠bucket_iter_right _b f) inv.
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
      rewrite reverse_app. iFrame. iSteps.
Qed.

Lemma bucket_iter_right_spec_persistent
  (_b : val) b (f : val) inv :
  PITER (ITER_SEQ (reverse b))
    (Pair V')
    (Bucket V' _b b)
    (λ x, let (_k, _v) := x in f _k _v)
    (hashtbl٠bucket_iter_right _b f) inv.
Proof.
  iApply is_persistent.
  - apply bucket_iter_right_spec.
  - iSteps. by rewrite reverse_involutive.
Qed.

Definition ITER_SEQ_REV_LOGICAL {_A A B} seq :=
  @ITER_LOGICAL Σ _A A B
    (λ h, h `prefix_of` reverse seq)
    (λ h, h = reverse seq).

Lemma bucket_iter_right_logical {V2}
  (V'' : lens V2) _b b inv :
  ITER_SEQ_REV_LOGICAL b
  (Pair V') (Pair V'')
  (Bucket V' _b b)
  (λ c, Bucket V'' _b (reverse c))%I inv.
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
    + iIntros "(%y & ? & (% & % & -> & ? & ?))".
      iStep. iFrame. rewrite reverse_app.
      rewrite reverse_singleton. iSteps.
Qed.

(* ∀ (C : Type -> Type) *)
(*   (A : Type) (A' : lens A) *)
(*   (R : ∀ B, lens B -> C B -> iProp) *)
(*   (c : C A) *)
(*   (Sep : C A -> lens A -> C val -> iProp), *)
(*   R A' c ⊢ ∃ c', R Val c' ∗ Sep c A' c'. *)

Lemma bucket_to_val `{PK : ∀ _k k, Persistent (K' _k k)} _b b :
  Bucket V' _b b ⊢
  ∃ b', Bucket Primitives.Val _b b' ∗
  ⌜ fst <$> b' = fst <$> b ⌝ ∗
  [∗ list] v;_v ∈ b;b', V' _v.2 v.2.
Proof.
  iIntros.
  iApply
    (bucket_iter_right_logical
       Primitives.Val _b b
       (λ h c,
         ⌜ fst <$> c = fst <$> h⌝ ∗
         [∗ list] v;_v ∈ h;c, V' _v.2 v.2)%I with
     "[] [] [] [$]").
  - iIntros "!> %% %_x %x". destruct _x as [_k _v], x as [k v].
    iIntros "% (%k' & %v' & %E & #K & V) (% & ?) **".
    injection E as E. subst k' v'.
    iStep. iExists (k, _v). subst.
    do 2 rewrite fmap_app. iSplit; last iSteps.
    rewrite big_sepL2_snoc. iSteps. auto with f_equal.
  - iSteps.
  - iPureIntro. apply prefix_nil.
  - iIntros "(% & % & -> & (%Hrev & ?) & ?)". iSteps.
    + rewrite fmap_reverse. iPureIntro.
      rewrite <- reverse_involutive. f_equal.
      by rewrite <- fmap_reverse.
    + rewrite-{2} (reverse_involutive b).
      iApply big_sepL2_reverse; last done.
Qed.

Context {V2: Type}.
Variable V2' : lens V2.

Definition inv_array_reached n m :=
  λ (h : bucket V) (i : Z),
         (forall k,
             indexZ k n < i → complete_key k m h).

Notation hmap V := (gmap K (list V)).

Definition inv_array_unreached n (m : hmap V) :=
  λ (h : bucket V) (i : Z),
    (forall k v,
        indexZ k n >= i → (k, v) ∉ h).

Definition inv_array (destructive : bool) inv arr (l : list val) tbl m (_ : Z) i : iProp :=
  ∃ (h : bucket V) (c : bucket val), inv h c ∗
         array_model arr (DfracOwn 1) l ∗
         Tbl V' (drop i l) (drop i tbl) ∗
         ⌜ inv_array_reached (len l) m h i ⌝ ∗
         ⌜ inv_array_unreached (len l) m h i ⌝.

Definition inv_bucket m h c inv b b' : iProp :=
  ∀ (h' : bucket V) (c' : bucket val),
    ⌜ h' = h ++ b ⌝ -∗
    ⌜ c' =  c ++ b'⌝ -∗
    inv h' c' ∗ ⌜ permitted m h' ⌝.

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

Lemma prefix_filter (P : (K * V) -> Prop) `{∀ x, Decision (P x)} :
  forall
    (l1 : bucket V) (l2 : bucket V),
    l1 `prefix_of` l2 →
    filter P l1 `prefix_of` filter P l2.
Proof.
  induction l1 as [|[k v] t Ih];
    intros l2 [l3 H1]. apply prefix_nil.
  rewrite H1. rewrite filter_cons. simpl.
  case_decide; subst.
  - rewrite filter_cons_True; auto. apply prefix_cons.
    apply Ih. by apply prefix_app_r.
  - rewrite filter_cons_False; auto.
    rewrite filter_app. by apply prefix_app_r.
Qed.

Lemma permitted_add_next :
  ∀ n k (v : V) b tbl i m h h' h'',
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
  { rewrite filter_key_app.
    rewrite Hfilterk'; try lia. list.
    erewrite Hvalid; auto.
    rewrite- fmap_reverse.
    rewrite <- filter_reverse.
    apply prefix_map.
    apply prefix_filter.
    subst. by rewrite E. }
  { rewrite app_assoc. rewrite filter_key_app.
    rewrite filter_key_cons_False.
    - intros ?. by subst.
    - list. apply Hpermitted. }
Qed.

Lemma permitted_start_next :
  ∀ n j (h : bucket V) m,
  (∀ k v, indexZ k n >= j → (k, v) ∉ h) →
  (∀ k, indexZ k n < j → complete_key k m h) →
  permitted m h.
Proof.
  intros n j h m H1 H2 k.
  destruct (decide (indexZ k n < j)).
  + by rewrite H2.
  + rewrite filter_key_nin; auto.
    apply prefix_nil.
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
  filter.
  set (i':=indexZ k n).
  destruct (decide (i' = j)); subst.
  { rewrite filter_key_nin; auto with lia.
    simpl. unfold filter_key.
    rewrite filter_reverse.
    rewrite fmap_reverse.
     f_equal.
    erewrite Hvalid; auto. }
  { erewrite filter_key_nin with (b:=reverse _); auto.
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

Ltac destructHashtblArray H :=
  iDestruct H as "(%vs & %tbl & % & Harray & (Htbl & % & % & % & %))".

Ltac destructHashtbl H :=
  set (x := ("(%lh & %arr & %card & %H1 & H2 & " ++ H ++ " & H3 & %)")%string);
  iDestruct H as x;
  destructHashtblArray H.

Lemma iter_aux_spec (arr f : val) (m : hmap V) inv :
  ITER_MAP_REV K' m V' Primitives.Val
    (HashtblArray V' arr m)
    (λ _, emp)%I
    (λ x, let (k, v) := x in f k v)
    (hashtbl٠iter_aux arr f) inv.
Proof.
  intro_iter.
  wp_rec. wp_pures.
  destructHashtblArray "Helts".
  wp_apply+ (array٠size𑁒spec with "Harray") as "Harray".
  iPoseProof (big_sepL2_length with "[$]") as "%".
  wp_apply+ (for𑁒spec (inv_array true inv arr vs tbl m) 0 (len vs) with "[Hinv Harray Htbl]"). 1: lia. iSplit.
  (* The invariant holds at the start of iteration *)
  + iStep 4. iSplit; iPureIntro.
    { intros ?**; rlist. pose (hash_nonneg k). lia. }
    { intros ?**. apply not_elem_of_nil. }
  + iIntros "!> % % % %".
    iIntros "(%h & %c & Hinv & Harray & Htbl & (% & %Hunreached))".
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
    iDestruct (Tbl_remove V' i (Z.to_nat i) vs tbl with "[//] [] [] [Htbl]") as "[Htbl ?]".
    { iPureIntro. lia. }
    { iPureIntro. lia. }
    { by rewrite Hi. }
    wp_apply (bucket_iter_right_spec Primitives.Val _
                (tbl !!! i) _
                (inv_bucket m h c inv)
             with "[] [Hinv] [] [$]") as "(% & % & -> & ? & _)"; try done.
    (* The correctness of the triple *)
    { iIntros "!> %b % % %x % ? Hinv -> % % ?".
      iDestruct ("Hinv" with "[%//] [%//]")
        as "[Hinv %]". destruct x.
      wp_apply ("Hstep" with "[$] [$] [//] []"); list.
      + iPureIntro.
        eapply permitted_add_next; eauto; first lia.
        intros. apply filter_key_nin. intros.
        apply Hunreached. rewrite H3. subst.
        by length.
      + iIntros "(% & ? & ?)". list. iStep.
        iFrame. iSteps. iPureIntro.
        eapply permitted_add_next; eauto.
        { lia. }
        intros. apply filter_key_nin.
        intros. apply Hunreached.
        rewrite H3. subst. lia. }
    (* The precondition of [bucket_iter_right] *)
    { unfold inv_bucket. list. iSteps. iPureIntro. eapply permitted_start_next; eauto. }
    { iPureIntro. apply prefix_nil. }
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
  + iIntros "(%h & % & ? & ? & ? & % & %)". iStep.
    iFrame. iPureIntro. intro. apply H4. lia.
Qed.

Lemma iter_rev_spec_destructive h (f : val) m inv:
  ITER_MAP_REV K' m V' Primitives.Val
    (Hashtbl V' h m)
    (λ _, emp)%I
    (λ x, let (k, v) := x in f k v)
    (hashtbl٠iter_rev h f) inv.
Proof.
  unfold ITER_MAP_REV. unfold_iter.
  iIntros "#Hstep Hinv %".
  iIntros "(%lh & %arr & % & %card & ? & S & ? & %) **".
  subst h. wp_rec.
  wp_load.
  wp_apply+ (iter_aux_spec with "[] [Hinv] [] [$]"); try done.
Qed.

(* Invariant for [resize] *)
Definition resize_inv new_arr (h : list (K * V)) (_ : list (K * V2)) : iProp :=
  ∃ m,
    HashtblArray V' new_arr m ∗
      ⌜ ∀ k, (filter_key k h) = reverse (m !!! k) ⌝.

Ltac eq_decide v1 v2 := destruct (decide (v1 = v2)).

Lemma resize_inv_step :
  forall (k : K) v k' (l : list V) b x,
    (∀ k, (filter_key k b) = reverse (x !!! k)) ->
    l = (filter_key k' (b ++ [(k, v)])) ->
    l = reverse (_add x k v !!! k').
Proof.
  intros k v k' l **.
  subst l. rewrite filter_key_app.
  eq_decide k k'.
  { subst. rewrite add_lookup_eq; auto.
    rewrite reverse_cons.
    filter. by f_equal. }
  { rewrite add_lookup_neq; auto. filter. by list. }
Qed.

Lemma hashtbl_extensionality h m1 m2 :
  ⌜∀ k, m1 !!! k = m2 !!! k⌝ -∗
  Hashtbl V' h m1 -∗
  Hashtbl V' h m2.
Proof.
  iIntros "%Helts S".
  destructHashtbl "S".
  unfold Hashtbl. iFrame. iSteps; iPureIntro.
  + intros ?**.
    rewrite <- Helts. eauto.
  + erewrite cardinality_extensionality; eauto.
    intro. by f_equal.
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
          Tbl V' (replicate n (§Nil)%V) (replicate n []).
Proof.
Admitted.

End Iter_proof.
Section resize_proof.
Context {V : Type} {IhV : Inhabited V}.
Variable V' : val -> V -> iProp.

Notation Hashtbl := (Hashtbl V').

Ltac destructHashtblArray H :=
  iDestruct H as "(%vs & %tbl & % & Harray & (Htbl & % & % & % & %))".

Ltac destructHashtbl H :=
  set (x := ("(%lh & %arr & %card & %H1 & H2 & " ++ H ++ " & H3 & %)")%string);
  iDestruct H as x;
  destructHashtblArray H.

Hint Rewrite
  @filter_nil
  @filter_cons_False
  @filter_cons_True
  using done : cfilter.

Ltac filter := autorewrite with cfilter.

Lemma resize_spec `{∀ _k k, Persistent (K' _k k)} (h : val) m :
  {{{ Hashtbl h m }}}
    hashtbl٠resize h
  {{{ RET (); Hashtbl h m }}}.
Proof.
  intro ϕ.
  iIntros "S Hϕ".
  wp_rec. destructHashtbl "S".
  subst h. wp_load.
  wp_apply (array٠size𑁒spec with "[Harray //]").
  iPoseProof (big_sepL2_length with "[$]") as "%".
  iIntros "Harray". wp_pures. wp_apply (array٠make_spec).
  { iPureIntro. lia. }
  iIntros "%new_arr Hnew". wp_pures.
  wp_load.
  assert (Hlen: n = len vs). { lia. }
  remember (fun: "k" "v" => hashtbl٠add' new_arr "k" "v")%V as f.
  wp_apply
    (iter_aux_spec V' Primitives.Val _ f m (resize_inv V' new_arr) with
      "[] [Hnew] [] [Harray Htbl]");
    try done.
  - iIntros "!>%% %_e %e % P (% & ? & %) -> % % ?".
    subst f.
    destruct _e, e.
    iDestruct "P" as "(% & % & -> & #K & ?)".
    wp_pures.
    wp_apply+ (add'_spec with "[$]").
    iIntros. iSteps.
    iPureIntro. intros. eapply resize_inv_step; subst; eauto.
  - iFrame. iExists ∅. iSplit; last (iPureIntro; done).
    iExists _, _. repeat iSplit; try iPureIntro.
    1: by iApply replicate_model.
    4: eauto. (* Try to find a way around this. *)
    all: eauto.
    + length. lia.
    + intros ????. do 2 list in *. intro Helem.
      by apply not_elem_of_nil in Helem.
    + intros ?**. do 2 list in *. erewrite lookup_total_empty.
      by subst.
  - iPureIntro. intros ?.
    apply prefix_nil.
  - subst n. iSteps.
    { by rewrite- Hlen. }
    iPureIntro.
    rewrite- Hlen. erewrite H5; eauto with lia.
  - iIntros "(% & % & (%Hcomplete & (%m' & ? & %) & _))".
    iStep 3. wp_store. iStep. iModIntro.
    assert (A : ∀ k, m !!! k = m' !!! k).
    { intro k. apply reverse_injective.
      by rewrite <- Hcomplete. }
    iApply (hashtbl_extensionality _ V' _ m' m); auto.
    do 2 iStep. iFrame. erewrite cardinality_extensionality; eauto.
    intro. by f_equal.
Qed.

Axiom hashtbl٠eq_spec : ∀ _k1 k1 _k2 k2,
  {{{ K' _k1 k1 ∗ K' _k2 k2 }}}
    hashtbl٠eq _k1 _k2
  {{{ b, RET #b; K' _k1 k1 ∗
                 K' _k2 k2 ∗
                 ⌜ b = true ↔ k1 = k2 ⌝ }}}.

Notation bucket := (bucket V).
Notation Bucket := (Bucket V').
Notation hmap := (gmap K (list V)).

Fixpoint find_assoc (b : bucket) (k : K) :=
  match b with
  |[] => inhabitant
  |h :: t =>
     let (k', v) := h in
     if decide (k' = k)
     then v
     else find_assoc t k
  end.

Lemma hashtbl٠find_bucket_spec {V2} (V2' : val -> V2 -> iProp) R _b b _k k
  `{∀ _v v, Persistent (V2' _v v)} :
  (∀ _v v1, V' _v v1 ⊢ V' _v v1 ∗ ∃ v2, V2' _v v2 ∗ ⌜ R v1 v2 ⌝) →
  {{{ Bucket _b b ∗ K' _k k }}}
    hashtbl٠find_bucket _b _k
  {{{ _v, RET _v; ∃ v, Bucket _b b ∗
         V2' _v v ∗ ⌜ R (find_assoc b k) v ⌝ ∗
         ⌜ filter_key k b ≠ [] ⌝ }}}.
Proof.
  iIntros "%H1 %ϕ [H K] ?".
  iInduction b as [|[k' v'] t Ih]
                    forall (_b); wp_rec.
  - simpl. iDestruct "H" as "->".
    wp_pures. wp_apply diverge.diverge𑁒spec.
  - simpl. iDestruct "H" as
      "(% & % & % & % & -> & ? & ? & ? & ? & K'' & V' & ?)".
    iSteps. iModIntro.
    wp_apply (hashtbl٠eq_spec with "[K'' K]").
    { iSteps. }
    iIntros "% (? & ? & %Heq)".
    destruct b.
    + wp_pures. wp_load.
      iAssert (V' _v v' ∗ ∃ v2, V2' _v v2 ∗ ⌜ R v' v2 ⌝)%I
        with "[V']" as "(? & % & #V2' & %)".
      { by iApply H1. }
      iStep 2. iModIntro.
      iFrame "V2'". iSplit; by rewrite decide_True; first tauto.
    + wp_load.
      iApply ("Ih" with "[$] [$]").
      iIntros "!> % (% & ? & V & ? & %)". iStep.
      rewrite decide_False. { by rewrite- Heq. }
      iFrame "V". iFrame. iSteps. destruct decide; done.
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
  find_assoc b k = b' !!! 0.
Proof.
  intros. induction b as [|[k' v] t Ih].
  - by subst.
  - simpl. case_decide.
    + subst. by filter.
    + apply Ih; auto. subst. by filter.
Qed.

Lemma find_spec V2 (V2' : val -> V2 -> iProp)
  `{∀ _k k, Persistent (K' _k k)}
  `{∀ _v v, Persistent (V2' _v v)} R _h _k k m :
  (∀ _v v1, V' _v v1 ⊢ V' _v v1 ∗ ∃ v2, V2' _v v2 ∗ ⌜ R v1 v2 ⌝) →
  {{{ Hashtbl _h m ∗ K' _k k }}}
    hashtbl٠find _h _k
  {{{ _v, RET _v; ∃ v,
          Hashtbl _h m ∗ ⌜ m !!! k ≠ [] ⌝ ∗
            V2' _v v ∗ ⌜ R ((m !!! k) !!! 0) v ⌝ }}}.
Proof.
  simpl. intros Hview ϕ.
  iIntros "[H #K] Hϕ".
  destructHashtbl "H".
  wp_rec. subst _h. wp_load.
  wp_pures.
  wp_apply (array٠size𑁒spec with "[$Harray]") as "Harray".
  iPoseProof (big_sepL2_length with "[$]") as "%Hlen".
  wp_apply+ (hashtbl٠index_spec with "[$K]").
  { iPureIntro. lia. }
  iIntros "% [_%]".
  wp_apply+ (array٠get𑁒spec with "[Harray]") as "[% Harray]".
  { iFrame. iPureIntro. intros.
    by rewrite list_lookup_alt. }
  wp_pures.
  iDestruct (Tbl_peek with "[$] [//] [//]") as "[? Htbl']".
  wp_apply (hashtbl٠find_bucket_spec V2' R (vs !!! r) (tbl !!! r) with "[$]").
  { iIntros. by iApply Hview. }
  iIntros "% (% & Hb & ? & View & %)".
  iStep. iFrame. iSplitR "View".
  - iSteps; rewrite Hlen; by subst.
  - erewrite H6; eauto. subst.
    rewrite- Hlen. iSplit; eauto. iSteps.
    by erewrite find_assoc_spec.
Qed.

End resize_proof.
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
  iFrame. rewrite cardinality_empty. iSplit; last auto.
  iExists _, _. repeat iSplit; try iPureIntro.
  - iApply replicate_model; eauto.
  - by list.
  - lia.
  - unfold no_garbage. intros ???? H4.
      do 2 list in *.
      by apply not_elem_of_nil in H4.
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
  iSteps.
Qed.

Lemma hashtbl٠inc_pop_spec K V
  (K' : val -> K -> iProp)
  (V' : val -> V -> iProp)
  `{∀ _k k, Persistent (K' _k k)}
  `{Ik:Inhabited K} `{Iv:Inhabited V}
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
  { admit. }
  { iSteps. pose (cardinality_add h) as Hc.
    unfold hashtbl٠cardinality in *.
    simpl in *. iPureIntro. rewrite (Hc c); lia. }
  iIntros. iApply "Hϕ".
  iFrame. unfold Primitives.Val.
  iExists _, _.
  by rewrite seq_get_lookup.
Admitted.

Global Instance hashtbl٠_find٠٠inst : hashtbl٠_find٠٠sig :=
  { hashtbl٠_find := hashtbl٠find }.

#[refine] Global Instance hashtbl٠_find_spec٠٠inst : hashtbl٠_find_spec٠٠sig := { }.
Proof.
  simpl. iIntros "* %%% [? #K'] ?".
  wp_apply ((find_spec K' V' V V' eq) with "[$]"); eauto.
  { iSteps. }
  rewrite seq_get_lookup; eauto.
  iStep 5. unfold gospelstdlib_proof.Proofs.lengthZ.
  rewrite H6. iSteps.
Qed.

Global Instance hashtbl٠_iter_rev٠٠inst : hashtbl٠_iter_rev٠٠sig :=
  { hashtbl٠_iter_rev := hashtbl٠iter_rev }.
Context {K V : Type}.
Context `{IhK: Inhabited K, IhV: Inhabited V}.
Variable K' : val -> K -> iProp.
Variable V' : val -> V -> iProp.
Context `{∀ _k k, Persistent (K' _k k)}.

Require Import borrow.

Notation bmap := (gmap K (list (borrow V))) (only parsing).

Notation BorrowHashtbl h m := (Hashtbl K' (Borrow V') h m).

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
  simpl. iIntros "* [? #K'] ?".
  wp_apply ((find_spec _ _ _ Primitives.Val (λ v _v, _v = value v)) with "[$]").
  - iIntros "* B". destruct v1.
    + simpl. by iSteps.
    + iDestruct "B" as "[-> ?]". iSteps.
  - iSteps.
Qed.

(* Lemma create_borrowable n : *)
(*   {{{ ⌜ n > 0 ⌝ }}} *)
(*     hashtbl٠create #n *)
(*     {{{ _h, RET _h; BorrowHashtbl _h ∅ }}}. *)
(* Proof. *)
(*   iIntros. *)
(*   wp_apply (hashtbl٠_create_spec (K:=K) (V:=val)); simpl; eauto. *)
(*   iIntros "%_h [_?]". iStep. *)
(*   iFrame. iSplit. *)
(*   { iPureIntro. intro. by rewrite lookup_total_empty. } *)
(*   { by iApply big_sepM_empty. } *)
(* Qed. *)

(* Notation cardinality := hashtbl٠cardinality. *)

(* (* Lemma population_borrowable _h h : *) *)
(* (*   {{{ BorrowHashtbl _h h }}} *) *)
(* (*     hashtbl٠_population _h *) *)
(* (*   {{{ n, RET #n; BorrowHashtbl _h h ∗ ⌜ n = cardinality h ⌝ }}}. *) *)
(* (* Proof. *) *)
(* (*   simpl. iIntros "%ϕ (% & H & % & ?) **". *) *)
(* (*   wp_apply (hashtbl٠_population_spec (K:=K) (V:=val) with "[H]"). *) *)
(* (*   { iFrame. } *) *)
(* (*   simpl. iIntros "% [? ->]". iStep. *) *)
(* (*   iFrame. iSplit; eauto. iPureIntro. *) *)
(* (*   simpl in *. *) *)
(* (* Admitted. *) *)

(* Lemma add_borrowable _h h _k k _v v : *)
(*   {{{ BorrowHashtbl _h h ∗ K' _k k ∗ V' _v v }}} *)
(*     hashtbl٠_add _h _k _v *)
(*     {{{ RET (); BorrowHashtbl _h (<[k:=Owned _v v :: h !!! k]>h) }}}. *)
(* Proof. *)
(*   iIntros "%ϕ ((% & H & % & B) & #K & V) ?". *)
(*   wp_apply (hashtbl٠_add_spec (K:=K) (V:=val) with "[H]"). *)
(*   { iFrame. by iFrame "K". } *)
(*   simpl. iIntros "(% & % & % & ? & -> & -> & ->)". iStep. *)
(*   iFrame. iSplit. *)
(*   { iPureIntro. intros k'. *)
(*     rewrite seq_get_lookup; eauto. *)
(*     destruct (decide (k' = k)). *)
(*     { subst k'. do 2 rewrite fin_maps.lookup_total_insert_eq. *)
(*       rewrite fmap_cons. *)
(*       by f_equal. } *)
(*     { do 2 (rewrite fin_maps.lookup_total_insert; *)
(*       rewrite decide_False; auto). } } *)
(*   { Search big_sepM bi_forall. *)
(*     remember (h !! k) as b'. *)
(*     destruct b'. *)
(*     - iApply (big_sepM_insert_override_2 with "[$]"); eauto. *)
(*       iIntros. simpl. iFrame. *)
(*       rewrite (lookup_total_correct _ _ l); auto. *)
(*     - iApply (big_sepM_insert); auto. *)
(*       rewrite lookup_total_alt. rewrite- Heqb'. *)
(*       iFrame. by simpl. } *)
(* Qed. *)

(* Lemma split_borrow_list l (i : nat) _v v : *)
(*   ⌜ l !! i = Some (Owned _v v) ⌝ -∗ *)
(*   Borrow_list l -∗ *)
(*   Borrow_list (<[i:=Borrowed _v]>l) ∗ V' _v v. *)
(* Proof. *)
(*   iInduction l as [|b l Ih] forall (i); iIntros "%Hi Hb". *)
(*   - by rewrite list.lookup_nil in Hi. *)
(*   - simpl. destruct i; rewrite list.lookup_cons in Hi. *)
(*     + rewrite insert_cons_l; auto. simpl. *)
(*       injection Hi as Hi. subst b. *)
(*       simpl. iDestruct "Hb" as "[[_?] ?]". *)
(*       by iFrame. *)
(*     + rewrite insert_cons_r; try lia. *)
(*       iSteps. iPureIntro. by rewrite Nat.sub_0_r. *)
(* Qed. *)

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
