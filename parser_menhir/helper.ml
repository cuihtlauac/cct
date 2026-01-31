let parse s =
  let lexbuf = Lexing.from_string s in
  try
    Parser.main Lexer.read lexbuf
  with
  | Parser.Error ->
      failwith (Printf.sprintf "Parse error at offset %d" (Lexing.lexeme_start lexbuf))
