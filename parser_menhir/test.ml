open Parser_menhir
open Ast

let parse s =
  let lexbuf = Lexing.from_string s in
  try
    Parser.main Lexer.read lexbuf
  with
  | Parser.Error ->
      failwith (Printf.sprintf "Parse error at offset %d" (Lexing.lexeme_start lexbuf))

let rec to_string = function
  | Var v -> v
  | Antiquot v -> "!" ^ v
  | Lambda (v, e) -> "[" ^ v ^ "]" ^ to_string e
  | Apply (Lambda _ as e1, e2) -> "((" ^ to_string e1 ^ ") " ^ to_string e2 ^ ")"
  | Apply (e1, e2) -> "(" ^ to_string e1 ^ " " ^ to_string e2 ^ ")"

let rec to_utf8_string e =
  match e with
  | Var v -> v
  | Antiquot v -> "!" ^ v
  | Lambda _ ->
      let rec collect_vars acc =
        function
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

let test name e =
  try
    let s = to_string e in
    let e_prime = parse s in
    let utf8 = to_utf8_string e in
    if e = e_prime then
      Printf.printf "[PASS] %-12s : %s\n" name utf8
    else
      Printf.printf "[FAIL] %-12s : Round-trip mismatch!\n       Original AST: %s\n       Reparsed AST: %s\n"
        name (to_string e) (to_string e_prime)
  with Failure msg ->
    Printf.printf "[FAIL] %-12s : Error during parse\n       %s\n       Input: %s\n" name msg (to_string e)
  | exn ->
    Printf.printf "[FAIL] %-12s : Exception\n       %s\n" name (Printexc.to_string exn)

let () =
  print_endline "=== Running Menhir Parser Tests ===";

  (* Helper constructors *)
  let var x = Var x in
  let lam x e = Lambda(x, e) in
  let app e1 e2 = Apply(e1, e2) in
  let lets x e1 e2 = app (lam x e2) e1 in

  (* Basic Constants & Combinators *)
  let tru = lam "x" (lam "y" (var "x")) in
  let fls = lam "x" (lam "y" (var "y")) in
  let pair = lam "x" (lam "y" (lam "p" (app (app (var "p") (var "x")) (var "y")))) in
  let fst = lam "p" (app (var "p") tru) in
  let snd = lam "p" (app (var "p") fls) in

  let zero = lam "s" (lam "z" (var "z")) in
  let one = lam "s" (lam "z" (app (var "s") (var "z"))) in
  let succ = lam "n" (lam "s" (lam "z" (app (var "s") (app (app (var "n") (var "s")) (var "z"))))) in
  let add = lam "m" (lam "n" (lam "s" (lam "z" (app (app (var "m") (var "s")) (app (app (var "n") (var "s")) (var "z")))))) in
  let mult = lam "f" (lam "g" (lam "x" (app (var "f") (app (var "g") (var "x"))))) in

  (* Predecessor *)
  let pred = 
    let loop = lam "p" (lets "pred" (app fst (var "p")) 
                         (app (app pair (app succ (var "pred"))) (var "pred"))) in
    lam "n" (app snd (app (app (var "n") loop) (app (app pair zero) zero)))
  in
  test "Predecessor" pred;

  (* Factorial *)
  let fact =
    let loop = lam "p" (lets "n" (app succ (app fst (var "p"))) 
                         (app (app pair (var "n")) (app (app mult (var "n")) (app snd (var "p"))))) in
    lam "n" (app snd (app (app (var "n") loop) (app (app pair zero) one)))
  in
  test "Factorial" fact;

  (* Fibonacci *)
  let fib =
    let loop = lam "p" (lets "fib1" (app fst (var "p")) 
                         (app (app pair (app (app add (var "fib1")) (app snd (var "p")))) (var "fib1"))) in
    lam "n" (app snd (app (app (var "n") loop) (app (app pair one) one)))
  in
  test "Fibonacci" fib;

  (* Existing Tests *)
  test "Identity" (lam "x" (var "x"));
  test "S" (lam "x" (lam "y" (lam "z" (app (app (var "x") (var "z")) (app (var "y") (var "z"))))));
  
  let y_inner = lam "x" (app (var "f") (app (var "x") (var "x"))) in
  test "Y" (lam "f" (app y_inner y_inner));

  test "Antiquot" (app (Ast.Antiquot "K") (Ast.Antiquot "I"));

  print_endline "=== Tests Completed ==="
