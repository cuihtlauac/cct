(**************************************************************************)
(*                                                                        *)
(*                          The Lambda Library                            *)
(*                                                                        *)
(*                              Gérard Huet                               *)
(*                                                                        *)
(**************************************************************************)

type expression =
  | Var of string
  | Lambda of string * expression
  | Apply of expression * expression

let ( let* ) = Parser.bind
let ( <|> ) = Parser.or_else
let ( <@> ) = Parser.app

open Parser

let ( *> ) pa_l pa_r = let* _ = pa_l in pa_r

let ws = kleene Char.whitespace

let token s =
  let rec loop s =
    match s () with
    | Seq.Nil -> success ()
    | Seq.Cons (c, s') ->
        let* _ = Char.single c in
        loop s'
  in loop (String.to_seq s)

let kw s =
  let* _ = token s in
  fun tok_seq ->
    match tok_seq () with
    | Seq.Cons (c, _) when (
        match Char.alphanum (Seq.return c) with
        | Some _ -> true
        | None -> c = '_'
      ) -> None
    | _ -> Some ((), tok_seq)

let binder =
  let comma = ws *> Char.single ',' *> ws in
  let flip_cons = Fun.flip Seq.cons in
  success (Seq.fold_left flip_cons) <@> map Seq.return word <@> kleene (comma *> word)

let rec expr_exp tok_seq =
  let var =
    let* v = word in
    if v = "let" || v = "in" then failure
    else success (Var v) in
    let bind =
      let* _ = Char.single '[' in
      let* _ = ws in
      let* b = binder in
      let* _ = ws in
      let* _ = Char.single ']' in
      let* _ = ws in
      let* e = lexpr_exp in
      success (Seq.fold_left (fun e v -> Lambda (v, e)) e b) in
    let apply_parens =
      let* _ = Char.single '(' in
      let* _ = ws in
      let* appl = lexpr_exp in
      let* _ = ws in
      let* _ = Char.single ')' in
      success appl in
    let let_in =
      let* _ = kw "let" in
      let* _ = ws in
      let* x = word in
      let* _ = ws in
      let* _ = Char.single '=' in
      let* _ = ws in
      let* e1 = lexpr_exp in
      let* _ = ws in
      let* _ = kw "in" in
      let* _ = ws in
      let* e2 = lexpr_exp in
      success (Apply (Lambda (x, e2), e1)) in
    (let_in <|> bind <|> apply_parens <|> var) tok_seq
  
  and lexpr_exp tok_seq =
    (let* e = expr_exp in
     let* es = kleene (let* _ = ws in expr_exp) in
     success (Seq.fold_left (fun acc e -> Apply (acc, e)) e es))
    tok_seq
  
  let rec to_string = function
    | Var v -> v
    | Lambda (v, e) -> "[" ^ v ^ "]" ^ to_string e
    | Apply (e1, e2) ->
        let s1 = match e1 with
          | Lambda _ -> "(" ^ to_string e1 ^ ")"
          | _ -> to_string e1
        in
        "(" ^ s1 ^ " " ^ to_string e2 ^ ")"
    let rec to_utf8_string e =
  match e with
  | Var v -> v
  | Lambda _ ->
      let rec collect_vars acc = function
        | Lambda (v, e) -> collect_vars (v :: acc) e
        | body -> (List.rev acc, body)
      in
      let (vars, body) = collect_vars [] e in
      "λ" ^ (String.concat " " vars) ^ ". " ^ to_utf8_string body
  | Apply (e1, e2) ->
      let s1 = match e1 with
        | Lambda _ -> "(" ^ to_utf8_string e1 ^ ")"
        | _ -> to_utf8_string e1
      in
      let s2 = match e2 with
        | Var _ -> to_utf8_string e2
        | _ -> "(" ^ to_utf8_string e2 ^ ")"
      in
      s1 ^ " " ^ s2

let parse s =
    let p =
      let* _ = ws in
      let* e = lexpr_exp in
      let* _ = ws in
      fun s -> match s () with
        | Seq.Nil -> Some (e, s)
        | _ -> None
    in
    match p (String.to_seq s) with
    | Some (e, _) -> e
    | None -> failwith ("Parse error: " ^ s)
  