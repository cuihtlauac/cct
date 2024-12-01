(**************************************************************************)
(*                                                                        *)
(*                          The Lambda Library                            *)
(*                                                                        *)
(*                              Gérard Huet                               *)
(*                                                                        *)
(* ©2002 Institut National de Recherche en Informatique et en Automatique *)
(**************************************************************************)
open Term
  
open Expression
  
open Camlp4.PreCast
  
open Syntax
  
(* The following grammar allows ML expressions and patterns for
   pure lambda expressions (concrete syntax)
   and closed pure lambda terms (abstract syntax with de Bruijn indexes) *)
module Gram = MakeGram(Lexer)
  
let term_exp_eoi = Gram.Entry.mk "term"
and expr_exp_eoi = Gram.Entry.mk "lambda"
  
let _ =
  let _ = (term_exp_eoi : 'term_exp_eoi Gram.Entry.t)
  and _ = (expr_exp_eoi : 'expr_exp_eoi Gram.Entry.t) in
  let grammar_entry_create = Gram.Entry.mk in
  let expr_exp : 'expr_exp Gram.Entry.t = grammar_entry_create "expr_exp"
  and exp_antiquot : 'exp_antiquot Gram.Entry.t =
    grammar_entry_create "exp_antiquot"
  and binder : 'binder Gram.Entry.t = grammar_entry_create "binder"
  and lexpr_exp : 'lexpr_exp Gram.Entry.t = grammar_entry_create "lexpr_exp"
  in
    (Gram.extend (term_exp_eoi : 'term_exp_eoi Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Snterm
                      (Gram.Entry.obj
                         (expr_exp_eoi : 'expr_exp_eoi Gram.Entry.t)) ],
                  (Gram.Action.mk
                     (fun (e : 'expr_exp_eoi) (_loc : Gram.Loc.t) ->
                        (Ast.ExApp (_loc,
                           (Ast.ExId (_loc,
                              (Ast.IdAcc (_loc,
                                 (Ast.IdUid (_loc, "Expression")),
                                 (Ast.IdLid (_loc, "parse")))))),
                           e) :
                          'term_exp_eoi)))) ]) ]))
          ());
     Gram.extend (expr_exp_eoi : 'expr_exp_eoi Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Snterm
                      (Gram.Entry.obj (expr_exp : 'expr_exp Gram.Entry.t));
                    Gram.Stoken
                      (((function | EOI -> true | _ -> false), "EOI")) ],
                  (Gram.Action.mk
                     (fun (__camlp4_0 : Gram.Token.t) (e : 'expr_exp)
                        (_loc : Gram.Loc.t) ->
                        match __camlp4_0 with
                        | EOI -> (e : 'expr_exp_eoi)
                        | _ -> assert false))) ]) ]))
          ());
     Gram.extend (expr_exp : 'expr_exp Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Skeyword "!";
                    Gram.Snterm
                      (Gram.Entry.obj
                         (exp_antiquot : 'exp_antiquot Gram.Entry.t)) ],
                  (Gram.Action.mk
                     (fun (x : 'exp_antiquot) _ (_loc : Gram.Loc.t) ->
                        (Ast.ExApp (_loc,
                           (Ast.ExId (_loc,
                              (Ast.IdAcc (_loc,
                                 (Ast.IdUid (_loc, "Expression")),
                                 (Ast.IdLid (_loc, "unparse")))))),
                           x) :
                          'expr_exp))));
                 ([ Gram.Skeyword "let";
                    Gram.Stoken
                      (((function | LIDENT ((_)) -> true | _ -> false),
                        "LIDENT _"));
                    Gram.Skeyword "="; Gram.Sself; Gram.Skeyword "in"; Gram.
                    Sself ],
                  (Gram.Action.mk
                     (fun (e2 : 'expr_exp) _ (e1 : 'expr_exp) _
                        (x : Gram.Token.t) _ (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x
                         in
                           Ast.ExApp (_loc,
                             (Ast.ExApp (_loc,
                                (Ast.ExId (_loc, (Ast.IdUid (_loc, "Apply")))),
                                (Ast.ExApp (_loc,
                                   (Ast.ExApp (_loc,
                                      (Ast.ExId (_loc,
                                         (Ast.IdUid (_loc, "Lambda")))),
                                      (Ast.ExStr (_loc, x)))),
                                   e2)))),
                             e1) :
                          'expr_exp))));
                 ([ Gram.Stoken
                      (((function | LIDENT ((_)) -> true | _ -> false),
                        "LIDENT _")) ],
                  (Gram.Action.mk
                     (fun (x : Gram.Token.t) (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x
                         in
                           Ast.ExApp (_loc,
                             (Ast.ExId (_loc, (Ast.IdUid (_loc, "Var")))),
                             (Ast.ExStr (_loc, x))) :
                          'expr_exp))));
                 ([ Gram.Skeyword "(";
                    Gram.Snterm
                      (Gram.Entry.obj (lexpr_exp : 'lexpr_exp Gram.Entry.t));
                    Gram.Skeyword ")" ],
                  (Gram.Action.mk
                     (fun _ (appl : 'lexpr_exp) _ (_loc : Gram.Loc.t) ->
                        (appl : 'expr_exp))));
                 ([ Gram.Skeyword "[";
                    Gram.Snterm
                      (Gram.Entry.obj (binder : 'binder Gram.Entry.t));
                    Gram.Skeyword "]"; Gram.Sself ],
                  (Gram.Action.mk
                     (fun (e : 'expr_exp) _ (b : 'binder) _
                        (_loc : Gram.Loc.t) ->
                        (let func v e =
                           Ast.ExApp (_loc,
                             (Ast.ExApp (_loc,
                                (Ast.ExId (_loc,
                                   (Ast.IdUid (_loc, "Lambda")))),
                                (Ast.ExStr (_loc, v)))),
                             e)
                         in List.fold_right func b e : 'expr_exp)))) ]) ]))
          ());
     Gram.extend (lexpr_exp : 'lexpr_exp Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Sself;
                    Gram.Snterm
                      (Gram.Entry.obj (expr_exp : 'expr_exp Gram.Entry.t)) ],
                  (Gram.Action.mk
                     (fun (e : 'expr_exp) (l : 'lexpr_exp)
                        (_loc : Gram.Loc.t) ->
                        (Ast.ExApp (_loc,
                           (Ast.ExApp (_loc,
                              (Ast.ExId (_loc, (Ast.IdUid (_loc, "Apply")))),
                              l)),
                           e) :
                          'lexpr_exp))));
                 ([ Gram.Snterm
                      (Gram.Entry.obj (expr_exp : 'expr_exp Gram.Entry.t)) ],
                  (Gram.Action.mk
                     (fun (e : 'expr_exp) (_loc : Gram.Loc.t) ->
                        (e : 'lexpr_exp)))) ]) ]))
          ());
     Gram.extend (binder : 'binder Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Stoken
                      (((function | LIDENT ((_)) -> true | _ -> false),
                        "LIDENT _"));
                    Gram.Skeyword ","; Gram.Sself ],
                  (Gram.Action.mk
                     (fun (b : 'binder) _ (x : Gram.Token.t)
                        (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x in x :: b :
                          'binder))));
                 ([ Gram.Stoken
                      (((function | LIDENT ((_)) -> true | _ -> false),
                        "LIDENT _")) ],
                  (Gram.Action.mk
                     (fun (x : Gram.Token.t) (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x in [ x ] :
                          'binder)))) ]) ]))
          ());
     Gram.extend (exp_antiquot : 'exp_antiquot Gram.Entry.t)
       ((fun () ->
           (None,
            [ (None, None,
               [ ([ Gram.Stoken
                      (((function | UIDENT ((_)) -> true | _ -> false),
                        "UIDENT _")) ],
                  (Gram.Action.mk
                     (fun (x : Gram.Token.t) (_loc : Gram.Loc.t) ->
                        (let x = Gram.Token.extract_string x
                         in Ast.ExId (_loc, (Ast.IdLid (_loc, ("_" ^ x)))) :
                          'exp_antiquot)))) ]) ]))
          ()))
  
let expr_exp = Gram.parse_string expr_exp_eoi
and term_exp = Gram.parse_string term_exp_eoi
  
let expand_expr loc _ s = expr_exp loc s
and expand_term loc _ s = term_exp loc s
and expand_str_item_expr loc _ s = Ast.StExp (loc, (expr_exp loc s))
and expand_str_item_term loc _ s = Ast.StExp (loc, (term_exp loc s))
  
let _ = Quotation.add "expr" Quotation.DynAst.expr_tag expand_expr
  
let _ = Quotation.add "term" Quotation.DynAst.expr_tag expand_term
  
let _ =
  Quotation.add "expr" Quotation.DynAst.str_item_tag expand_str_item_expr
  
let _ =
  Quotation.add "term" Quotation.DynAst.str_item_tag expand_str_item_term
  
let _ = Quotation.default := "term"
  

