%{
open Ast_marked
%}

%token <string> ID
%token LBRACKET "["
%token RBRACKET "]"
%token LPAREN "("
%token RPAREN ")"
%token COMMA ","
%token HASH "#"
%token BANG "!"
%token EOF

%start <Ast_marked.marked_expression> main

%%

main:
| e = expr; EOF { e }

expr:
| e = app_expr
    { e }

app_expr:
| e1 = app_expr; e2 = simple_expr
    { MApply(false, e1, e2) }
| e = simple_expr
    { e }

simple_expr:
| x = ID
    { MVar x }
| "!"; x = ID
    { MAntiquot x }
| "("; "#"; e = app_expr; ")"
    { match e with
      | MApply(false, e1, e2) -> MApply(true, e1, e2)
      | _ -> failwith "# must mark an application" }
| "("; e = expr; ")"
    { e }
| "["; vars = separated_nonempty_list(",", ID); "]"; body = simple_expr
    { List.fold_right (fun v acc -> MLambda(v, acc)) vars body }
