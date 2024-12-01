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
  
open Camlp4.PreCast
  
open Syntax
  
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
  
(***********)
(* Grammar *)
(***********)
module Gram = MakeGram(Lexer)
  
let marked = Gram.Entry.mk "marks"
and mnamed = Gram.Entry.mk "mnamed"
and lmnamed = Gram.Entry.mk "lmnamed"
and mbinder = Gram.Entry.mk "mbinder"
  
let _ =
  let _ = (marked : 'marked Gram.Entry.t)
  and _ = (mbinder : 'mbinder Gram.Entry.t)
  and _ = (lmnamed : 'lmnamed Gram.Entry.t)
  and _ = (mnamed : 'mnamed Gram.Entry.t)
  in
    (Gram.extend (marked : 'marked Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Snterm
                      (Gram.Entry.obj (mnamed : 'mnamed Gram.Entry.t));
                    Gram.Stoken
                      (((function | EOI -> true | _ -> false), "EOI")) ],
                  (Gram.Action.mk
                     (fun (__camlp4_0 : Gram.Token.t) (e : 'mnamed)
                        (_loc : Gram.Loc.t) ->
                        match __camlp4_0 with
                        | EOI -> (mparse e : 'marked)
                        | _ -> assert false))) ]) ]))
          ());
     Gram.extend (mnamed : 'mnamed Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Stoken
                      (((function | LIDENT ((_)) -> true | _ -> false),
                        "LIDENT _")) ],
                  (Gram.Action.mk
                     (fun (x : Gram.Token.t) (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x in MVar x :
                          'mnamed))));
                 ([ Gram.Skeyword "(";
                    Gram.Snterm
                      (Gram.Entry.obj (lmnamed : 'lmnamed Gram.Entry.t));
                    Gram.Skeyword ")" ],
                  (Gram.Action.mk
                     (fun _ (e : 'lmnamed) _ (_loc : Gram.Loc.t) ->
                        (e : 'mnamed))));
                 ([ Gram.Skeyword "("; Gram.Skeyword "#";
                    Gram.Snterm
                      (Gram.Entry.obj (lmnamed : 'lmnamed Gram.Entry.t));
                    Gram.Skeyword ")" ],
                  (Gram.Action.mk
                     (fun _ (e : 'lmnamed) _ _ (_loc : Gram.Loc.t) ->
                        (match e with
                         | MApply (false, x, y) -> MApply (true, x, y)
                         | _ -> fail () : 'mnamed))));
                 ([ Gram.Skeyword "[";
                    Gram.Snterm
                      (Gram.Entry.obj (mbinder : 'mbinder Gram.Entry.t));
                    Gram.Skeyword "]"; Gram.Sself ],
                  (Gram.Action.mk
                     (fun (e : 'mnamed) _ (b : 'mbinder) _
                        (_loc : Gram.Loc.t) ->
                        (let func v e = MLambda (v, e)
                         in List.fold_right func b e : 'mnamed)))) ]) ]))
          ());
     Gram.extend (lmnamed : 'lmnamed Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Sself;
                    Gram.Snterm
                      (Gram.Entry.obj (mnamed : 'mnamed Gram.Entry.t)) ],
                  (Gram.Action.mk
                     (fun (e : 'mnamed) (l : 'lmnamed) (_loc : Gram.Loc.t) ->
                        (MApply (false, l, e) : 'lmnamed))));
                 ([ Gram.Snterm
                      (Gram.Entry.obj (mnamed : 'mnamed Gram.Entry.t)) ],
                  (Gram.Action.mk
                     (fun (e : 'mnamed) (_loc : Gram.Loc.t) -> (e : 'lmnamed)))) ]) ]))
          ());
     Gram.extend (mbinder : 'mbinder Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Stoken
                      (((function | LIDENT ((_)) -> true | _ -> false),
                        "LIDENT _"));
                    Gram.Skeyword ","; Gram.Sself ],
                  (Gram.Action.mk
                     (fun (b : 'mbinder) _ (x : Gram.Token.t)
                        (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x in x :: b :
                          'mbinder))));
                 ([ Gram.Stoken
                      (((function | LIDENT ((_)) -> true | _ -> false),
                        "LIDENT _")) ],
                  (Gram.Action.mk
                     (fun (x : Gram.Token.t) (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x in [ x ] :
                          'mbinder)))) ]) ]))
          ()))
  
let mark = Gram.parse_string marked (Loc.mk "From string")
  
(***********)
(* Printer *)
(***********)
(* Prints bound variables as x1,x2,... and free variables as G1,G2,... *)
let print_marked l =
  let rec print_rec env depth =
    let rec printer flag =
      function
      | MRef n ->
          printf "%s"
            (if n >= depth then free_var (n - depth) else List.nth env n)
      | MApp (b, l1, l2) ->
          (if flag then printf "@[<1>(" else ();
           if b then printf "#" else ();
           printer false l1;
           printf " ";
           printer true l2;
           if flag then printf ")@]" else ())
      | abs ->
          let (names, body) = peel depth [] abs
          in
            (print_binder (List.rev names);
             print_rec (names @ env) (depth + (List.length names)) body)
    and peel d names =
      function
      | MAbs l ->
          let depth = d + 1 in
          let name = bound_var depth in peel depth (name :: names) l
      | other -> (names, other)
    and print_binder =
      function
      | [] -> ()
      | x :: rest ->
          (printf "@[<1>[%s" x;
           List.iter (fun x -> printf ",%s" x) rest;
           printf "]@]")
    in printer true
  in print_rec [] 0 l
  
(* #install_printer print_marked; *)
(* Reduce a marked to head normal form *)
let rec hmnf =
  function
  | MRef n -> MRef n
  | MAbs lam -> MAbs (hmnf lam)
  | MApp (true, (MAbs lam), lam2) -> hmnf (msubst lam2 lam)
  | MApp (true, _, _) -> error "Marked non-redex - illegal"
  | MApp (false, lam1, lam2) ->
      let lam' = hmnf lam1
      in
        (match lam' with
         | MAbs lam -> hmnf (msubst lam2 lam)
         | _ -> MApp (false, lam', lam2))
  
(* Normal-order normal form *)
let rec mnf =
  function
  | MRef n -> MRef n
  | MAbs lam -> MAbs (mnf lam)
  | MApp (true, (MAbs lam), lam2) -> hmnf (msubst lam2 lam)
  | MApp (true, _, _) -> error "Marked non-redex - illegal"
  | MApp (false, lam1, lam2) ->
      let lam1' = hmnf lam1
      in
        (match lam1' with
         | MAbs lam -> mnf (msubst lam2 lam)
         | _ -> MApp (false, (mnf lam1'), (mnf lam2)))
  

