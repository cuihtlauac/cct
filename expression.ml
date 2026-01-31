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
let index_of (id : string) env =
  let rec search n =
    function
    | name :: names -> if name = id then n else search (n + 1) names
    | [] -> error "Unbound identifier"
  in
  search 0 env

(* parsing terms in an environment *)
let rec parse_env env =
  function
  | Var name -> (
      try Ref (index_of name env)
      with Failure _ -> error "Expression not closed")
  | Lambda (id, conc) -> Abs (parse_env (id :: env) conc)
  | Apply (conc1, conc2) -> App (parse_env env conc1, parse_env env conc2)

(* parse : (expression -> term)   parses closed terms *)
let parse = parse_env []

(*************)
(* Unparsing *)
(*************)

(* Unparsing convention: bound variables are printed x0, x1, ... 
   Free variables are printed u0, u1, ... *)
(* lexical conventions *)
let bound_var n = "x" ^ string_of_int n
let free_var n = "u" ^ string_of_int n

(* expression *)
let expression free_vars =
  let rec expr env depth =
    function
    | Ref n -> Var (if n >= depth then free_var (n - depth) else List.nth env n)
    | App (u, v) -> Apply (expr env depth u, expr env depth v)
    | Abs t ->
        let x = bound_var depth in
        Lambda (x, expr (x :: env) (depth + 1) t)
  in
  expr free_vars (List.length free_vars)

(* unparse : term -> expression *)
let unparse = expression []

(***********)
(* Printer *)
(***********)

(* Prints bound variables as x0,x1,... and free variables as u0,u1,... *)
let print_term t =
  let rec print_rec env depth flag t =
    match t with
    | Ref n ->
        Printf.printf "%s" (if n >= depth then free_var (n - depth) else List.nth env n)
    | App (u, v) ->
        let pr_app u v =
          print_rec env depth false u;
          Printf.printf " ";
          print_rec env depth true v
        in
        if flag then (
          Printf.printf "(";
          pr_app u v;
          Printf.printf ")")
        else pr_app u v
    | abs ->
        let names, body = peel depth [] abs in
        print_binder (List.rev names);
        print_rec (names @ env) (depth + List.length names) flag body
  and peel depth names =
    function
    | Abs t ->
        let name = bound_var depth in
        peel (depth + 1) (name :: names) t
    | other -> (names, other)
  and print_binder =
    function
    | [] -> ()
    | x :: rest ->
        Printf.printf "[%s" x;
        List.iter (fun x -> Printf.printf ",%s" x) rest;
        Printf.printf "]"
  in
  print_rec [] 0 true t;
  Printf.printf "\n"