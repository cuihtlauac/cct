%{
open Ast
%}

%token <string> ID
%token LBRACKET "["
%token RBRACKET "]"
%token LPAREN "("
%token RPAREN ")"
%token COMMA ","
%token EQUAL "="
%token BANG "!"
%token LET "let"
%token IN "in"
%token EOF

%start <Ast.expression> main

%%

main:
| e = expr; EOF { e }

expr:
| "let"; x = ID; "="; e1 = expr; "in"; e2 = expr
    { Apply(Lambda(x, e2), e1) }
| e = app_expr
    { e }

app_expr:
| e1 = app_expr; e2 = simple_expr
    { Apply(e1, e2) }
| e = simple_expr
    { e }

simple_expr:
| x = ID
    { Var x }
| "!"; x = ID
    { Antiquot x }
| "("; e = expr; ")"
    { e }
| "["; vars = separated_nonempty_list(",", ID); "]"; body = simple_expr
    { List.fold_right (fun v acc -> Lambda(v, acc)) vars body }
