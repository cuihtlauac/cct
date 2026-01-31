(* Test the PPX extension for lambda term syntax *)

let () =
  let i = [%term "[x]x"] in
  let expected = Expression.parse (Expression.Lambda ("x", Expression.Var "x")) in
  if i = expected then
    print_endline "PPX Test Identity: PASS"
  else
    print_endline "PPX Test Identity: FAIL";

  let s = [%term "[x,y,z]((x z) (y z))"] in
  let expected_s = Expression.parse (
    Expression.Lambda ("x", Expression.Lambda ("y", Expression.Lambda ("z",
      Expression.Apply (Expression.Apply (Expression.Var "x", Expression.Var "z"),
                       Expression.Apply (Expression.Var "y", Expression.Var "z")))))
  ) in
  if s = expected_s then
    print_endline "PPX Test S Combinator: PASS"
  else
    print_endline "PPX Test S Combinator: FAIL"

(* Antiquotation: !X refers to variable _X *)
let _S = [%term "[x,y,z]((x z) (y z))"]
let _K = [%term "[x,y]x"]

let () =
  let sk = [%term "(!S !K)"] in
  (* We can't easily check 'sk' without evaluating but we can check it compiles *)
  ignore sk;
  print_endline "PPX Test Antiquotation: Compiled successfully"
