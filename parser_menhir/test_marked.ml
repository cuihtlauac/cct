open Parser_menhir_marked
open Ast_marked

let parse = Helper_marked.parse

let rec to_string = function
  | MVar v -> v
  | MAntiquot v -> "!" ^ v
  | MLambda (v, e) -> "[" ^ v ^ "]" ^ to_string e
  | MApply (marked, e1, e2) ->
      let mark = if marked then "#" else "" in
      "(" ^ mark ^ to_string e1 ^ " " ^ to_string e2 ^ ")"

let rec to_utf8_string e =
  match e with
  | MVar v -> v
  | MAntiquot v -> "!" ^ v
  | MLambda _ ->
      let rec collect_vars acc = function
        | MLambda (v, e) -> collect_vars (v :: acc) e
        | body -> (List.rev acc, body)
      in
      let (vars, body) = collect_vars [] e in
      "λ" ^ (String.concat " " vars) ^ ". " ^ to_utf8_string body
  | MApply (marked, e1, e2) ->
      let mark = if marked then "#" else "" in
      let s1 = match e1 with
        | MLambda _ -> "(" ^ to_utf8_string e1 ^ ")"
        | _ -> to_utf8_string e1
      in
      let s2 = match e2 with
        | MVar _ | MAntiquot _ -> to_utf8_string e2
        | _ -> "(" ^ to_utf8_string e2 ^ ")"
      in
      mark ^ s1 ^ " " ^ s2

let test name input expected_str =
  try
    let e = parse input in
    let s = to_string e in
    if s = expected_str then
      Printf.printf "[PASS] %-20s : %s\n" name (to_utf8_string e)
    else
      Printf.printf "[FAIL] %-20s : expected %s, got %s\n" name expected_str s
  with Failure msg ->
    Printf.printf "[FAIL] %-20s : %s\n" name msg

let () =
  print_endline "=== Running Marked Parser Tests ===";

  (* Basic expressions *)
  test "Variable" "x" "x";
  test "Identity" "[x]x" "[x]x";
  test "K combinator" "[x,y]x" "[x][y]x";

  (* Unmarked application *)
  test "Simple app" "(f x)" "(f x)";
  test "Nested app" "((f x) y)" "((f x) y)";
  test "App in lambda" "[x](x y)" "[x](x y)";

  (* Marked redex *)
  test "Marked redex" "(#[x]x y)" "(#[x]x y)";
  test "Marked K" "(#[x,y]x a)" "(#[x][y]x a)";
  test "Nested marked" "((#[x]x y) z)" "((#[x]x y) z)";

  (* Multiple applications with marks *)
  test "Mixed marks" "(#f (#g x))" "(#f (#g x))";

  (* From redexes.ml examples *)
  test "Subst example" "[y](y [z]z)" "[y](y [z]z)";

  (* Antiquotation *)
  test "Antiquot" "(!K !I)" "(!K !I)";
  test "Marked antiquot" "(#!F x)" "(#!F x)";

  print_endline "=== Tests Completed ==="
