let parse s =
  let lexbuf = Lexing.from_string s in
  try
    Parser_marked.main Lexer_marked.read lexbuf
  with
  | Parser_marked.Error ->
      failwith (Printf.sprintf "Parse error at offset %d" (Lexing.lexeme_start lexbuf))
