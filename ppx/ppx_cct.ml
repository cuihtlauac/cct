open Ppxlib

let name = "cct"

let expand ~loc ~path:_ (s : string) =
  let ast =
    try Parser_menhir.Helper.parse s
    with Failure msg ->
      Location.raise_errorf ~loc "Parse error: %s" msg
  in
  let rec lift (e : Parser_menhir.Ast.expression) =
    match e with
    | Var x -> [%expr Expression.Var [%e Ast_builder.Default.estring ~loc x]]
    | Lambda (x, body) ->
        [%expr
          Expression.Lambda
            ([%e Ast_builder.Default.estring ~loc x], [%e lift body])]
    | Apply (e1, e2) ->
        [%expr Expression.Apply ([%e lift e1], [%e lift e2])]
    | Antiquot x ->
        [%expr Expression.unparse [%e Ast_builder.Default.evar ~loc ("_" ^ x)]]
  in
  [%expr Expression.parse [%e lift ast]]

let term_extension =
  Extension.declare "term" Extension.Context.expression
    Ast_pattern.(single_expr_payload (estring __))
    expand

let rule = Ppxlib.Context_free.Rule.extension term_extension

let () = Ppxlib.Driver.register_transformation name ~rules:[rule]
