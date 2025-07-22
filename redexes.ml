(**************************************************************************)
(*                                                                        *)
(*                          The Lambda Library                            *)
(*                                                                        *)
(*                              Gérard Huet                               *)
(*                                                                        *)
(* ©2002 Institut National de Recherche en Informatique et en Automatique *)
(**************************************************************************)
open Format

open Util

open Term

open Expression

open Lambda_

open Reduction

(* Sets of positions as marked terms *)
(* We want to represent sets of redex positions in a term. We want these
sets to be structured by the prefix ordering of positions. This way
any two positions will share their common prefix. The most natural
solution is to represent positions as marks in the term itself.
Since in the following we shall care only about residuals of redexes, we
only need marks at the App nodes. These marked terms will represent one
step of parallel reduction of all the marked redexes, or orthogonally
the set of residuals of a set of redexes by some derivation. *)
type redexes =
  (* terms with boolean marks at applications *)
  | MRef of int
  | (* x *)
  MAbs of redexes
  | (* [x]t *)
  MApp of bool * redexes * redexes

(* (t u) or (#t u) *)
(* We define substitution just like for ordinary terms *)
(* Recomputes references of global variables across n levels of bindings *)
let mlift n =
  let rec mlift_rec k =
    let rec mlift_k =
      function
      | MRef i -> if i < k then MRef i else MRef (n + i)
      | MAbs lam -> MAbs (mlift_rec (k + 1) lam)
      | MApp (b, lam, lam') -> MApp (b, (mlift_k lam), (mlift_k lam'))
    in mlift_k
  in mlift_rec 0

let msubst lam =
  let rec subst_lam n =
    let rec subst_n =
      function
      | MRef k ->
          if k = n
          then mlift n lam
          else if k < n then MRef k else MRef (k - 1)
      | MAbs lam' -> MAbs (subst_lam (n + 1) lam')
      | MApp (b, lam1, lam2) -> MApp (b, (subst_n lam1), (subst_n lam2))
    in subst_n
  in subst_lam 0

(* Ex {x<-[z]z} [y](y x)  =>  [y](y [z]z)
 (msubst (MAbs (MRef 0)) (MAbs (MApp False (MRef 0) (MRef 1))) =
               (MAbs (MApp False (MRef 0) (MAbs (MRef 0))))); *)
(* The following just for testing *)
(* Concrete syntax: marked terms *)
type mconcrete =
  | MVar of string
  | (* x *)
  MLambda of string * mconcrete
  | (* [x]t *)
  MApply of bool * mconcrete * mconcrete

(* (t1 t2) *)
(***********)
(* parsing *)
(***********)
(* parsing marked expressions in an environment *)
let rec mparse_env lvars =
  let rec abstract =
    function
    | MVar name ->
        (try MRef (index_of name lvars)
         with | (* Global(name) *) Failure _ -> error "Expression not closed")
    | MLambda (id, c) -> MAbs (mparse_env (id :: lvars) c)
    | MApply (b, c1, c2) -> MApp (b, (abstract c1), (abstract c2))
  in abstract

(* mparser : (concrete -> redexes)   parses closed marked terms *)
let mparse = mparse_env []

(*************)
(* Unparsing *)
(*************)
let mconcrete free_vars =
  let rec concrete_rec env depth =
    function
    | MRef n ->
        MVar (if n >= depth then free_var (n - depth) else List.nth env n)
    | MAbs l ->
        let x = bound_var depth
        in MLambda (x, (concrete_rec (x :: env) (depth + 1) l))
    | MApp (b, l1, l2) ->
        MApply (b, (concrete_rec env depth l1), (concrete_rec env depth l2))
  in concrete_rec free_vars (List.length free_vars)

(* unmparser : marked -> concrete *)
let unmparse = mconcrete []
