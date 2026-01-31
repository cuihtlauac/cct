open Ppxlib

let name = "cct_marked"

let expand ~loc ~path:_ (s : string) =
  let ast =
    try Parser_menhir_marked.Helper_marked.parse s
    with Failure msg ->
      Location.raise_errorf ~loc "Parse error: %s" msg
  in
  let rec lift (e : Parser_menhir_marked.Ast_marked.marked_expression) =
    match e with
    | MVar x -> [%expr Redexes.MVar [%e Ast_builder.Default.estring ~loc x]]
    | MLambda (x, body) ->
        [%expr
          Redexes.MLambda
            ([%e Ast_builder.Default.estring ~loc x], [%e lift body])]
    | MApply (marked, e1, e2) ->
        [%expr Redexes.MApply
          ([%e Ast_builder.Default.ebool ~loc marked], [%e lift e1], [%e lift e2])]
    | MAntiquot x ->
        [%expr Redexes.unmparse [%e Ast_builder.Default.evar ~loc ("_" ^ x)]]
  in
  [%expr Redexes.mparse [%e lift ast]]

let marked_extension =
  Extension.declare "marked" Extension.Context.expression
    Ast_pattern.(single_expr_payload (estring __))
    expand

let rule = Ppxlib.Context_free.Rule.extension marked_extension

let () = Ppxlib.Driver.register_transformation name ~rules:[rule]
