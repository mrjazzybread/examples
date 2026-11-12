(*@ open Sequence *)
(*@ open Fin_maps *)

let[@zoo.opaque] eq _ _ = assert false
let[@zoo.opaque] hash _ = assert false

(* ∃ (v : list val) tbl n, array_model h (DfracOwn 1) v ∗
       Tbl v tbl ∗
       ⌜ n = len tbl ⌝ ∗ ⌜0 < n⌝%Z ∗
       ⌜ no_garbage n tbl ⌝ ∗ ⌜ valid_buckets n tbl m ⌝ *)

type ('k, 'v) bucket =
  | Nil
  | Cons of {
      mutable key : 'k;
      mutable data : 'v;
      mutable next : ('k, 'v) bucket;
    }
(*@ mutable model : ('k * 'v) sequence *)
(* ∃ ℓ arr (c : Z), *)
(*   ⌜ h = #ℓ ⌝ ∗ ℓ.[buckets] ↦ arr ∗ HashtblArray arr m *)
(*                    ∗ ℓ.[size] ↦ #c ∗ ⌜ c = cardinality m ⌝. *)

type ('k, 'v) tbl = {
  mutable buckets : ('k, 'v) bucket array;
  mutable size : int;
}
(*@ mutable model : ('k, 'v sequence) fin_map *)

(*@ lens ArrayTbl : ('k, 'v) bucket array ▷ ('v sequence) *)

type ('k, 'v) t = ('k, 'v) tbl

(*@ function hash (k : 'k) : integer *)
(*@ function index (k : 'k) (n : integer) : integer = mod (hash k) n *)

let index (k : 'k) (n : int) : int = hash k mod n
(*@ ensures result = hash k *)

let add' (arr : ('k, 'v) bucket array) (k : 'k) (v : 'v) =
  let n = Array.size arr in
  let i = index k n in
  arr.(i) <- Cons { key = k; data = v; next = arr.(i) }
(* ensures
      let b = old (Sequence.cons v arr[k]) in
      h = old (add k b arr) *)

let rec bucket_iter_right (b : ('k, 'v) bucket) (f : 'k -> 'v -> unit) : unit =
  match b with
  | Nil -> ()
  | Cons b ->
      bucket_iter_right b.next f;
      f b.key b.data

let iter_aux (buckets : ('k, 'v) bucket array) (f : 'k -> 'v -> unit) =
  for i = 0 to Array.size buckets - 1 do
    bucket_iter_right buckets.(i) f
  done

let iter_rev (h : ('k, 'v) tbl) (f : 'k -> 'v -> unit) = iter_aux h.buckets f

let resize (h : ('k, 'v) tbl) =
  let len = Array.size h.buckets * 2 in
  let new_buckets = Array.make len Nil in
  iter_aux h.buckets (fun k v -> add' new_buckets k v);
  h.buckets <- new_buckets
(*@ ensures True *)

(*@ function cardinality (m : ('k, 'v sequence) fin_map) : integer =
      fold (λ k s acc -> acc + length s) 0 m *)

let inc_pop (h : ('k, 'v) tbl) =
  h.size <- h.size + 1;
  let pop = population h in
  let cap = Array.size h.buckets * 2 in
  if pop > cap then resize h
(* Cannot give a spec to this function *)

(*@ function ([_]) (m : ('k, 'v sequence) fin_map) (k : 'k) : 'v sequence =
      if lookup m k = None then [] else m[k] *)

(* Fixpoint find_assoc (b : bucket) (k : K) := *)
(*   match b with *)
(*   |[] => inhabitant *)
(*   |h :: t => *)
(*      let (k', v) := h in *)
(*      if decide (k' = k) *)
(*      then v *)
(*      else find_assoc t k *)
(*   end. *)

(*@ function find_assoc (k : 'k) (b : ('k * 'v) sequence) : 'v *)
(*@ function filter_key (k : 'k) (l : ('k * 'v) sequence) : ('k * 'v) sequence =
      filter (λ x -> let k', _ = x in k' = k) l *)

let rec find_bucket (b : ('k, 'v) bucket) (k : 'k) : 'v =
  match b with
  | Nil -> raise Not_found
  | Cons x -> if eq x.key k then x.data else find_bucket x.next k
(*@ ensures result = find_assoc k b
    ensures filter_key k b <> [] *)

let create (n : int) : ('k, 'v) tbl = { buckets = Array.make n Nil; size = 0 }
(*@ requires n > 0
    ensures result = ∅ *)

let add (h : ('k, 'v) tbl) (k : 'k) (v : 'v) =
  add' h.buckets k v;
  inc_pop h
(*@ consumes k, v
    modifies h
    ensures
      let b = old (Sequence.cons v h[k]) in
      h = old (add k b h) *)

let population (h : ('k, 'v) tbl) : int = h.size
(*@ ensures result = cardinality h *)

let find (h : ('k, 'v) tbl) (k : 'k) : 'v =
  let arr = h.buckets in
  let b = arr.(index k (Array.size arr)) in
  find_bucket b k
(*@ requires persistent 'k 'v
    preserves h @ ('K, 'V) T
    ensures result = Sequence.hd (h[k]) *)
