Require Import Gospel.iris.base.

Require Import stdpp.gmap.

Require Import
  Stdlib.Floats.Floats
  Stdlib.ZArith.BinIntDef
  Stdlib.Strings.Ascii.

Require Import
  zoo.prelude
  zoo.diaframe.diaframe
  zoo.language.notations
  zoo.language.typeclasses
  zoo.language.notations.

Local Open Scope Z_scope.

Section Spec.

  Context `{zoo_G : !ZooG Σ}.

  Notation iProp := (iProp Σ).

  Import Primitives.

  Class hashtbl٠T٠٠sig `{ZooG Σ}  := {
    hashtbl٠T :
      forall {K} {V},
      forall `{Inhabited K} `{Inhabited V}, val ->
      (val -> K -> iProp) ->
      (val -> V -> iProp) ->
      (gospelstdlib٠Fin_maps٠t K (gospelstdlib٠sequence V)) ->
      iProp
  }.

  Class hashtbl٠_create٠٠sig  := { hashtbl٠_create : val }.

  Class hashtbl٠_create_spec٠٠sig `{@hashtbl٠_create٠٠sig}
  `{@hashtbl٠T٠٠sig zoo_G}
   := {
    hashtbl٠_create_spec :
      forall {V} {K}, ∀
      `{Inhabited V}
      `{Inhabited K}
      (_n : val)
      (n : integer)
      (V' : val -> V -> iProp)
      (K' : val -> K -> iProp),

      {{{  ocamlprimitives٠Int  _n n ∗⌜ n > 0 ⌝  }}}
      hashtbl٠_create  _n
      {{{  _h , RET _h;

      ocamlprimitives٠Int  _n n ∗hashtbl٠T

      _h
      K'
      V'
      (gospelstdlib٠Fin_maps٠__empty (V := gospelstdlib٠sequence V) (K := K))

       }}}

  }.

  Definition hashtbl٠__seq_get {V} {K} `{@Inhabited V} `{@Inhabited K} (m : gospelstdlib٠fin_map K (gospelstdlib٠sequence V))
  (k : K)
  : gospelstdlib٠sequence V :=
    if decide ((gospelstdlib٠Fin_maps٠lookup m k) = gospelstdlib٠None) then
    gospelstdlib٠Sequence٠__empty
    else
    gospelstdlib٠Fin_maps٠__seq_get m k.

  Class hashtbl٠_add٠٠sig  := { hashtbl٠_add : val }.

  Class hashtbl٠_add_spec٠٠sig `{@hashtbl٠_add٠٠sig}
  `{@hashtbl٠T٠٠sig zoo_G}
   := {
    hashtbl٠_add_spec :
      forall {V} {K}, ∀
      `{Inhabited V}
      `{Inhabited K}
      (_h : val)
      (h : gospelstdlib٠fin_map K (gospelstdlib٠sequence V))
      (_k : val)
      (k : K)
      (_v : val)
      (v : V)
      (V' : val -> V -> iProp)
      (K' : val -> K -> iProp),

      {{{  hashtbl٠T  _h K' V' h ∗K'  _k k ∗V'  _v v   }}}
      hashtbl٠_add  _h _k _v
      {{{ RET ();

      ∃
      (_h' : gospelstdlib٠fin_map K (gospelstdlib٠sequence V))
      (_k' : val)
      (_v' : val),

      hashtbl٠T  _h K' V' _h' ∗Val  _k _k' ∗Val  _v _v' ∗⌜
      let '( b )  :=
      gospelstdlib٠Sequence٠cons v (hashtbl٠__seq_get h k)
      in
      _h' = (gospelstdlib٠Fin_maps٠add k b h)
      ⌝

       }}}

  }.

  Class hashtbl٠_find٠٠sig  := { hashtbl٠_find : val }.

  Class hashtbl٠_find_spec٠٠sig `{@hashtbl٠_find٠٠sig}
  `{@hashtbl٠T٠٠sig zoo_G}
   := {
    hashtbl٠_find_spec :
      forall {V} {K}, ∀
      `{Inhabited V}
      `{Inhabited K}
      (_h : val)
      (h : gospelstdlib٠fin_map K (gospelstdlib٠sequence V))
      (_k : val)
      (k : K)
      (V' : val -> V -> iProp)
      (K' : val -> K -> iProp)
      `{∀ _v v, Persistent (K' _v v)}
      `{∀ _v v, Persistent (V' _v v)}
,

      {{{  hashtbl٠T  _h K' V' h ∗K'  _k k   }}}
      hashtbl٠_find  _h _k
      {{{  _v , RET _v;

      hashtbl٠T  _h K' V' h ∗K'  _k k ∗V'
       _v (gospelstdlib٠Sequence٠hd (hashtbl٠__seq_get h k)) ∗
       ⌜ gospelstdlib٠Sequence٠length (hashtbl٠__seq_get h k) > 0 ⌝
       }}}


  }.

  Definition hashtbl٠cardinality {V} {K} `{@Inhabited V} `{@Inhabited K} (m : gospelstdlib٠fin_map K (gospelstdlib٠sequence V))
  : integer :=
    gospelstdlib٠Fin_maps٠fold (fun (k : K)
    =>
    fun (s : gospelstdlib٠sequence V)
    =>
    fun (acc : integer) => acc + (gospelstdlib٠Sequence٠length s)) 0 m.

  Class hashtbl٠_population٠٠sig  := { hashtbl٠_population : val }.

  Class hashtbl٠_population_spec٠٠sig `{@hashtbl٠_population٠٠sig}
  `{@hashtbl٠T٠٠sig zoo_G}
   := {
    hashtbl٠_population_spec :
      forall {V} {K}, ∀
      `{Inhabited V}
      `{Inhabited K}
      (_h : val)
      (h : gospelstdlib٠fin_map K (gospelstdlib٠sequence V))
      (V' : val -> V -> iProp)
      (K' : val -> K -> iProp),

      {{{  hashtbl٠T  _h K' V' h   }}}
      hashtbl٠_population  _h
      {{{  _n , RET _n;

      hashtbl٠T  _h K' V' h ∗ocamlprimitives٠Int
       _n (hashtbl٠cardinality h)
       }}}

  }.

  Class hashtbl٠_iter_rev٠٠sig  := { hashtbl٠_iter_rev : val }.

End Spec.

Module Type Obligations.

  Section Spec.

    Context `{zoo_G : !ZooG Σ}.

    (* Lens hashtbl٠T *)

    Global Declare Instance hashtbl٠T٠٠inst : hashtbl٠T٠٠sig.

    (* Program Value hashtbl٠_create *)

    Global Declare Instance hashtbl٠_create٠٠inst : hashtbl٠_create٠٠sig.

    (* Separation Logic Triple hashtbl٠_create_spec *)

    Global Declare Instance hashtbl٠_create_spec٠٠inst : hashtbl٠_create_spec٠٠sig.

    (* Program Value hashtbl٠_add *)

    Global Declare Instance hashtbl٠_add٠٠inst : hashtbl٠_add٠٠sig.

    (* Separation Logic Triple hashtbl٠_add_spec *)

    Global Declare Instance hashtbl٠_add_spec٠٠inst : hashtbl٠_add_spec٠٠sig.

    (* Program Value hashtbl٠_find *)

    Global Declare Instance hashtbl٠_find٠٠inst : hashtbl٠_find٠٠sig.

    (* Separation Logic Triple hashtbl٠_find_spec *)

    Global Declare Instance hashtbl٠_find_spec٠٠inst : hashtbl٠_find_spec٠٠sig.

    (* Program Value hashtbl٠_population *)

    Global Declare Instance hashtbl٠_population٠٠inst : hashtbl٠_population٠٠sig.

    (* Separation Logic Triple hashtbl٠_population_spec *)

    Global Declare Instance hashtbl٠_population_spec٠٠inst : hashtbl٠_population_spec٠٠sig.

    (* Program Value hashtbl٠_iter_rev *)

    Global Declare Instance hashtbl٠_iter_rev٠٠inst : hashtbl٠_iter_rev٠٠sig.

  End Spec.

End Obligations.
