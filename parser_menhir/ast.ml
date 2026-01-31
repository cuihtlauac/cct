type expression =
  | Var of string
  | Lambda of string * expression
  | Apply of expression * expression
  | Antiquot of string
