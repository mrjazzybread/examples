(*@ open Sequence *)
(*@ open Fin_maps *)

type ('k, 'v) t
(*@ model : ('k, 'v sequence) fin_map *)

val create : int -> ('k, 'v) t
(*@ h = create n
    requires n > 0
    ensures h = ∅ *)

(*@ function ([_]) (m : ('k, 'v sequence) fin_map) (k : 'k) : 'v sequence =
      if lookup m k = None then [] else m[k] *)

val add : ('k, 'v) t -> 'k -> 'v -> unit
(*@ add h k v
    consumes k @ 'K
    consumes v @ 'V
    modifies h @ ('K, 'V) T
    ensures
      let b = old (Sequence.cons v h[k]) in
      h = old (add k b h) *)

val find : ('k, 'v) t -> 'k -> 'v
(*@ v = find h k
    requires persistent 'k 'v
    preserves h @ ('K, 'V) T
    ensures v = Sequence.hd (h[k])
    ensures length (h[k]) > 0
    raises Not_found
      ensures h[k] = [] *)

(* ('k, 'v borrowed) fin_map *)

(* BorrowHashtbl h m := ∃ m', *)
(*    Hashtbl h Val Val m' ∗ *)
(*      ∀ k, match m k with *)
(*           |Owned (v, l) -> *)
(*             V v (m' k) ∗ *)
(*               ⌜ Forall (λ v', m' k = v') l ⌝ *)
(*           |Borrowed l -> ⌜ Forall (λ v', m' k = v') l ⌝ *)

(* val tbl_borrow : ('k, 'v) hashtbl -> 'k -> 'v -> unit
    ∀ h k v l alias,
    consumes h @ BorrowHashtbl
    requires h[k] = Owned(v, l) ∧ alias ∈ l
    produces h @ BorrowHashtbl
    produces alias @ 'V
    ensures h = old (add h k (Borrowed l)) ∧ alias = v *)

(* v = find h k
   persistent 'k
   modifies h @ ('K, 'V♭) T
   produces v @ Val
   ensures h = old (add k (pin (h[k]) v) h) *)

(*@ function cardinality (m : ('k, 'v sequence) fin_map) : integer =
      fold (λ k s acc -> acc + length s) 0 m *)

val population : ('k, 'v) t -> int
(*@ n = population h
    ensures n = cardinality h *)

val iter_rev : ('k, 'v) t -> ('k -> 'v -> unit) -> unit

(* @ predicate permitted *)
(*     (m : fin_map val (val sequence)) (h : ('k * 'v) sequence) *)

(* val iter : *)
(* (\*@ iter_rev h f m, *)
(*     ITER *)
(*     ~permitted:(permitted m) *)
(*     ~complete:(complete m) *)
(*     ~step:(fun x => let (k, v) = x in f k v) *\) *)
