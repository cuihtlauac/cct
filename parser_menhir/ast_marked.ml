(* AST for marked lambda expressions (redexes) *)
(* The boolean in MApply indicates whether the application is a marked redex *)

type marked_expression =
  | MVar of string
  | MLambda of string * marked_expression
  | MApply of bool * marked_expression * marked_expression
  | MAntiquot of string
