(**************************************************************************)
(*                                                                        *)
(*                          The Lambda Library                            *)
(*                                                                        *)
(*                              Gérard Huet                               *)
(*                                                                        *)
(* ©2002 Institut National de Recherche en Informatique et en Automatique *)
(**************************************************************************)
open Util
  
(* term : abstract syntax *)
type term =
  | Ref of int
  | (* variables as reference depth *)
  Abs of term
  | (* abstraction [x]t             *)
  App of term * term

(* application (t u)            *)
let abs t = Abs t
and app f x = App (f, x)
  
let abstract n = iter abs n
  
(***********)
(* Closure *)
(***********)
(* term valid in a context of n free variables *)
let rec valid_at_depth n =
  function
  | Ref m -> m < n
  | Abs t -> valid_at_depth (n + 1) t
  | App (t, u) -> (valid_at_depth n t) && (valid_at_depth n u)
  
let closed_term = valid_at_depth 0
  
(* (valid_at_depth n t) <=> (closed_term (abstract n t)) *)
let min_context_depth =
  let rec min_rec n =
    function
    | Ref m -> (m - n) + 1
    | Abs t -> min_rec (n + 1) t
    | App (t, u) -> max (min_rec n t) (min_rec n u)
  in min_rec 0
  
let closure t = abstract (min_context_depth t) t
  
(****************)
(* Substitution *)
(****************)
(* Recomputes references of global variables across n levels of bindings. *)
(*  If (valid_at_depth n t), then (valid_at_depth (n+k) (lift k t)). *)
let lift n =
  let rec lift_rec k =
    let rec lift_k =
      function
      | Ref i ->
          if i < k
          then Ref i
          else (* bound variables are invariant *) Ref (n + i)
      | (* free variables are relocated by n *) Abs t ->
          Abs (lift_rec (k + 1) t)
      | App (t, u) -> App ((lift_k t), (lift_k u))
    in lift_k
  in lift_rec 0
  
let _ =
  assert
    ((lift 1 (Abs (App ((Ref 0), (Ref 1))))) = (Abs (App ((Ref 0), (Ref 2)))))
  
(* The substitution function. Let n,t,u be such that (valid_at_depth (n+1) t)
   and (valid_at_depth n u). We substitute u for Ref(1) in t by (subst u t).
   The typical case is ([x]t u), which beta-reduces to (subst u t). *)
let subst w =
  let rec subst_w n =
    function
    | Ref k ->
        if k = n
        then lift n w
        else (* substituted variable *)
          if k < n then Ref k else (* bound variables *) Ref (k - 1)
    | (* free variables *) Abs t -> Abs (subst_w (n + 1) t)
    | App (t, u) -> App ((subst_w n t), (subst_w n u))
  in subst_w 0
  
(* Example: 
  let f = <<[x][y](y [z](x z))>>
  and x = <<[z]z>> in
  match f with [ Abs body -> subst x body | _ -> fail() ];
i.e. subst (Abs (Ref 0)) (Abs (App (Ref 0) (Abs (App (Ref 2) (Ref 0)))))
= Abs (App (Ref 0) (Abs (App (Abs (Ref 0)) (Ref 0))))
= << [y](y [z]([u]u z)) >> *)
(**************************)
(* Computation strategies *)
(**************************)
(* 1. Normal order or call by need or lazy evaluation *)
(* 1.1. Head normal form *)
(* a. Strong reduction *)
(* Reduce a term to head normal form *)
let rec hnf =
  function
  | Ref n -> Ref n
  | Abs t -> Abs (hnf t)
  | App (t, u) ->
      (match hnf t with | Abs w -> hnf (subst u w) | h -> App (h, u))
  
(* A term t is said to be defined or solvable if hnf(t) terminates *)
(* b. Weak reduction *)
(* Weak head normal form *)
let rec whnf =
  function
  | App (t, u) ->
      (match whnf t with | Abs w -> whnf (subst u w) | h -> App (h, u))
  | x -> x
  
(* 1.2. Normal form *)
(* a. Strong reduction *)
(* Normal-order normal form *)
let rec nf =
  function
  | Ref n -> Ref n
  | Abs t -> Abs (nf t)
  | App (t, u) ->
      (match hnf t with | Abs w -> nf (subst u w) | h -> App ((nf h), (nf u)))
  
(* b. Weak reduction *)
(* Weak normal form - not usual *)
let rec wnf =
  function
  | App (t, u) ->
      (match whnf t with
       | Abs w -> wnf (subst u w)
       | h -> App ((wnf h), (wnf u)))
  | x -> x
  
(* 2. Applicative order or call by value or eager evaluation *)
(* a. Strong reduction *)
(* Applicative-order normal form *)
let rec vnf =
  function
  | Ref n -> Ref n
  | Abs t -> Abs (vnf t)
  | App (t, u) ->
      let v = vnf u
      in
        (match whnf t with
         | (* whnf ! *) Abs w -> vnf (subst v w)
         | h -> App ((vnf h), v))
  
(* b. Weak reduction *)
(* Applicative-order weak normal form *)
let rec vwnf =
  function
  | App (f, x) ->
      let vx = vwnf x
      in (match vwnf f with | Abs t -> vwnf (subst vx t) | t -> App (t, vx))
  | t -> t
  
(* Note: ML basically uses the vwnf evaluation strategy *)
(**************************************)
(* Lambda conversion by normalisation *)
(**************************************)
let rec conv t s =
  match ((whnf t), (whnf s)) with
  | (Ref m, Ref n) -> m = n
  | (Abs t, Abs s) -> conv t s
  | (App (t1, t2), App (s1, s2)) -> (conv t1 s1) && (conv t2 s2)
  | _ -> false
  

