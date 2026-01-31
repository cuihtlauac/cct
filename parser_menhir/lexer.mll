{
open Parser
}

let white = [' ' '\t' '\n' '\r']+
let id_char = ['a'-'z' 'A'-'Z' '0'-'9' '_']
let id = id_char+

rule read = parse
| white { read lexbuf }
| "let" { LET }
| "in" { IN }
| "=" { EQUAL }
| "[" { LBRACKET }
| "]" { RBRACKET }
| "(" { LPAREN }
| ")" { RPAREN }
| "," { COMMA }
| "!" { BANG }
| id { ID (Lexing.lexeme lexbuf) }
| eof { EOF }
| _ { failwith ("Unexpected character: " ^ Lexing.lexeme lexbuf) }

