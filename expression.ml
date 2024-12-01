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
  
(* Concrete syntax for lambda-expressions *)
type expression =
  | Var of string
  | Lambda of string * expression
  | Apply of expression * expression

(***********)
(* Parsing *)
(***********)
(* environment *)
type environment = string list

(* Computing an index in an environment *)
let index_of (id : string) =
  let rec search n =
    function
    | name :: names -> if name = id then n else search (n + 1) names
    | [] -> error "Unbound identifier"
  in search 0
  
(* parsing terms in an environment *)
let rec parse_env env =
  let rec abstract =
    function
    | Var name ->
        (try Ref (index_of name env)
         with | Failure _ -> error "Expression not closed")
    | Lambda (id, conc) -> Abs (parse_env (id :: env) conc)
    | Apply (conc1, conc2) -> App ((abstract conc1), (abstract conc2))
  in abstract
  
(* parse : (expression -> term)   parses closed terms *)
let parse = parse_env []
  
(*************)
(* Unparsing *)
(*************)
(* Unparsing convention: bound variables are printed x0, x1, ... 
   Free variables are printed u0, u1, ... *)
(* lexical conventions *)
let bound_var n = "x" ^ (string_of_int n)
and free_var n = "u" ^ (string_of_int n)
  
(* expression *)
let expression free_vars =
  let rec expr env depth =
    function
    | Ref n ->
        Var (if n >= depth then free_var (n - depth) else List.nth env n)
    | App (u, v) -> Apply ((expr env depth u), (expr env depth v))
    | Abs t ->
        let x = bound_var depth
        in Lambda (x, (expr (x :: env) (depth + 1) t))
  in expr free_vars (List.length free_vars)
  
(* match <<[u][z,y][x,x'](x x' y z u)>> with
    [ Abs (Abs (Abs l)) -> expression ["y";"z"] l
    | _ -> error "Parser anomaly"
    ];
   = [x2][x3](x2 x3 y z u0)  *)
(* unparse : term -> expression *)
let unparse = expression []
  
(***********)
(* Printer *)
(***********)
(* Prints bound variables as x0,x1,... and free variables as u0,u1,... *)
let rec print_term t =
  let rec print_rec env depth =
    let rec printer flag =
      function
      | Ref n ->
          printf "%s"
            (if n >= depth then free_var (n - depth) else List.nth env n)
      | App (u, v) ->
          let pr_app u v = (printer false u; printf " "; printer true v)
          in
            if flag
            then (printf "@[<1>("; pr_app u v; printf ")@]")
            else pr_app u v
      | abs ->
          let (names, body) = peel depth [] abs
          in
            (print_binder (List.rev names);
             print_rec (names @ env) (depth + (List.length names)) body)
    in printer true
  in print_rec [] 0 t
and peel depth names =
  function
  | Abs t -> let name = bound_var depth in peel (depth + 1) (name :: names) t
  | other -> (names, other)
and print_binder =
  function
  | [] -> ()
  | x :: rest ->
      (printf "@[<1>[%s" x;
       List.iter (fun x -> printf ",%s" x) rest;
       printf "]@]")
  

