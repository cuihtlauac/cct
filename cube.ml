(**************************************************************************)
(*                                                                        *)
(*                          The Lambda Library                            *)
(*                                                                        *)
(*                              Gérard Huet                               *)
(*                                                                        *)
(* ©2002 Institut National de Recherche en Informatique et en Automatique *)
(**************************************************************************)
open Util
  
open Term
  
open Expression
  
open Lambda_
  
open Reduction
  
open Redexes
  
(* marks : redexes -> position list *)
let rec marks =
  function
  | MRef _ -> []
  | MAbs e -> sons F (marks e)
  | MApp (true, (MAbs e), r) ->
      (root :: (sons (A L) (sons F (marks e)))) @ (sons (A R) (marks r))
  | MApp (true, _, _) -> error "Only redexes ought to be marked"
  | MApp (false, l, r) -> (sons (A L) (marks l)) @ (sons (A R) (marks r))
  
(* (marks (mark "[y](#[x1,x2](#[z]x2 y) y)") = [[F]; [F; A L; F; F]]); *)
(* The marked translation of a term *)
let rec void =
  function
  | Ref k -> MRef k
  | Abs e -> MAbs (void e)
  | App (l, r) -> MApp (false, (void l), (void r))
  
let is_void e = (marks e) = []
  
(* The reverse translation *)
let rec unmark =
  function
  | MRef k -> Ref k
  | MAbs e -> Abs (unmark e)
  | MApp (_, l, r) -> App ((unmark l), (unmark r))
  
let erase e = void (unmark e)
  
let is_marking (e, t) = (unmark e) = t
  
(* Two marked terms e and e' are compatible iff they have the same unmarking *)
let compatible (e, e') = (unmark e) = (unmark e')
  
(* Adding a mark to a marked term e at a redex position u *)
let add_mark e u =
  let rec mark_rec =
    function
    | (MApp (_, ((MAbs _ as l)), r), []) -> MApp (true, l, r)
    | (MAbs e, F :: u) -> MAbs (mark_rec (e, u))
    | (MApp (b, l, r), A L :: u) -> MApp (b, (mark_rec (l, u)), r)
    | (MApp (b, l, r), A R :: u) -> MApp (b, l, (mark_rec (r, u)))
    | _ -> error "There is no redex at this position"
  in mark_rec (e, u)
  
(* marking a set of redexes in a term *)
let marking t = List.fold_left add_mark (void t)
  
(* The singleton set of redexes [u] in term t *)
let singleton (t, u) = add_mark (void t) u
  
(* For every correctly marked e, i.e. such that marks(e) succeeds,
   e = marking (unmark e) (marks e) *)
(* All redex positions in a marked term *)
let rec reds =
  function
  | MRef _ -> []
  | MAbs e -> sons F (reds e)
  | MApp (_, (MAbs e), r) ->
      (root :: (sons (A L) (sons F (reds e)))) @ (sons (A R) (reds r))
  | MApp (_, l, r) -> (sons (A L) (reds l)) @ (sons (A R) (reds r))
  
(* The unmarked redexes *)
let rec umr =
  function
  | MRef _ -> []
  | MAbs e -> sons F (umr e)
  | MApp (false, (MAbs e), r) ->
      (root :: (sons (A L) (sons F (umr e)))) @ (sons (A R) (umr r))
  | MApp (_, l, r) -> (sons (A L) (umr l)) @ (sons (A R) (umr r))
  
(* Note. For a correctly marked term e, 
   reds(e) is the union of marks(e) and umr(e). *)
(* The Boolean algebra of mutually compatible redexes *)
(* The fully marked term: all redexes are marked *)
let full t = marking t (redexes t)
  
let rec sub =
  function
  | (MRef k, MRef k') -> if k = k' then true else error "Incompatible terms"
  | (MAbs e, MAbs e') -> sub (e, e')
  | (MApp (true, e, f), MApp (false, e', f')) ->
      if (compatible (e, e')) && (compatible (f, f'))
      then false
      else error "Incompatible terms"
  | (MApp (_, e, f), MApp (_, e', f')) -> (sub (e, e')) && (sub (f, f'))
  | _ -> error "Incompatible terms"
  
(* sub(e,f)=True iff marks(e) is a subset of marks(f) *)
(* For every set e compatible with term t, sub(e,full t). 
   Actually, the set of redexes compatible with a given term t has 
   the structure of a Boolean algebra, with ordering sub, minimal element 
   (void t), maximal element (full t), union union and intersection inter *)
let rec union =
  function
  | (MRef k, MRef k') ->
      if k = k' then MRef k else error "Incompatible terms"
  | (MAbs e, MAbs e') -> MAbs (union (e, e'))
  | (MApp (false, e, f), MApp (false, e', f')) ->
      MApp (false, (union (e, e')), (union (f, f')))
  | (MApp (_, e, f), MApp (_, e', f')) ->
      MApp (true, (union (e, e')), (union (f, f')))
  | _ -> error "Incompatible terms"
  
let rec inter =
  function
  | (MRef k, MRef k') ->
      if k = k' then MRef k else error "Incompatible terms"
  | (MAbs e, MAbs e') -> MAbs (inter (e, e'))
  | (MApp (true, e, f), MApp (true, e', f')) ->
      MApp (true, (inter (e, e')), (inter (f, f')))
  | (MApp (_, e, f), MApp (_, e', f')) ->
      MApp (false, (inter (e, e')), (inter (f, f')))
  | _ -> error "Incompatible terms"
  
(**************)
(* Derivation *)
(**************)
(* A pair (e,r) of compatible redex sets represents the reduction of e,
   and the residuals of its marked redexes, along one step of parallel
   reduction of all the redexes marked in r. The reduction is said to
   be singleton if marks(r) is singleton, empty if marks(r)=[]. *)
let rec derive d d' =
  match (d, d') with
  | (MRef k, MRef k') ->
      if k = k' then MRef k else error "Incompatible terms"
  | (MAbs e, MAbs e') -> MAbs (derive e e')
  | (MApp (_, (MAbs e), f), MApp (true, (MAbs e'), f')) ->
      let body = derive e e' and arg = derive f f' in msubst arg body
  | (MApp (b, e, f), MApp (false, e', f')) ->
      MApp (b, (derive e e'), (derive f f'))
  | _ -> error "Incompatible terms"
  
(* infix \ used for derive below *)
(* Now the residuals of the redexes marks(vv) by the reduction which
   contracts the redexes marks(uu) are obtained as marks(vv\uu);
   the redexes created by this reduction are given by Umr(vv\uu). 
   We leave to the reader to verify that 
      (reduce t u) = let uu=mark(t) in unmark(uu\(add_mark uu u)),
   and that (redex t v) => (residuals t u v) = marks(vv\uu)
            where vv=singleton(t,v) and uu=singleton(t,u).
 
   We define parallel reduction of terms in a similar manner: *)
(* assuming is_marking(e,t) *)
let par_reduce t e = unmark (derive (void t) e)
  
let full_reduction t = par_reduce t (full t)
  
(* Gross iterates full reduction to a normal form if possible *)
let rec gross t = if is_normal t then t else gross (full_reduction t)
  

