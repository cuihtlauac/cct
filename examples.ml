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
  
open Lambda_
  
(* Standard combinators *)
let _I = Expression.parse (Lambda ("x", (Var "x")))
and (* Identity *) _K =
  Expression.parse (Lambda ("x", (Lambda ("y", (Var "x")))))
and (* Constant generator (Kestrel) *) _S =
  Expression.parse
    (Lambda ("x",
       (Lambda ("y",
          (Lambda ("z",
             (Apply ((Apply ((Var "x"), (Var "z"))),
                (Apply ((Var "y"), (Var "z")))))))))))
and (* Shonfinkel's composition (Stirling) *) _A =
  Expression.parse
    (Lambda ("f", (Lambda ("x", (Apply ((Var "f"), (Var "x")))))))
and (* Application *) _B =
  Expression.parse
    (Lambda ("f",
       (Lambda ("g",
          (Lambda ("x", (Apply ((Var "f"), (Apply ((Var "g"), (Var "x")))))))))))
and (* Composition *) _C =
  Expression.parse
    (Lambda ("f",
       (Lambda ("x",
          (Lambda ("y", (Apply ((Apply ((Var "f"), (Var "y"))), (Var "x")))))))))
  
(* Transposition *)
(* Paradoxical combinators *)
let _Delta = Expression.parse (Lambda ("x", (Apply ((Var "x"), (Var "x")))))
  
let _Omega =
  Expression.parse
    (Apply ((Expression.unparse _Delta), (Expression.unparse _Delta)))
  
let _Y =
  Expression.parse
    (Lambda ("f",
       (Apply
          ((Lambda ("x", (Apply ((Var "f"), (Apply ((Var "x"), (Var "x"))))))),
          (Lambda ("x", (Apply ((Var "f"), (Apply ((Var "x"), (Var "x")))))))))))
  
(* Omega conv (Y I) *)
(* J not separable from i *)
let _J =
  Expression.parse
    (Apply ((Expression.unparse _Y),
       (Lambda ("u",
          (Lambda ("x",
             (Lambda ("y",
                (Apply ((Var "x"), (Apply ((Var "u"), (Var "y")))))))))))))
  
(********************)
(* Counter examples *)
(********************)
(* Omega has no whnf, it is totally undefined *)
(* absOmega has a whnf (itself), but no hnf (i.e. hnf(absOmega) loops) *)
let absOmega = Expression.parse (Lambda ("x", (Expression.unparse _Omega)))
  
(* absOmega has a wnf, but no nf; it has a vwnf, but no vnf *)
(* wide has a whnf [x]t, t has a whnf, etc, but wide has no hnf *)
let wide =
  Expression.parse
    (Apply ((Expression.unparse _Y),
       (Lambda ("e", (Lambda ("x", (Var "e")))))))
  
(* delay has a hnf (itself), but no nf *)
let delay =
  Expression.parse
    (Lambda ("x", (Apply ((Var "x"), (Expression.unparse _Omega)))))
  
(* Y has a hnf [x](x (y x)), (Y x)  has a hnf (x (y x)), etc, but Y has no nf.
Its Bohm tree is [x](x (x ... )) *)
(* Similarly deep has for Bohm tree [x1](x1 [x2](x2 [x3](x3 ... ))) *)
let deep =
  Expression.parse
    (Apply ((Expression.unparse _Y),
       (Lambda ("e", (Lambda ("x", (Apply ((Var "x"), (Var "e")))))))))
  
(* app_Omega has a hnf, but no wnf *)
let app_Omega = App ((Ref 0), _Omega)
  
(* danger has a nf (_I), but no vnf (not even a vwnf) *)
let danger =
  Expression.parse
    (Apply ((Apply ((Expression.unparse _K), (Expression.unparse _I))),
       (Expression.unparse _Omega)))
  
(* caution and all its subterms have a nf, but it has no vnf *)
let caution =
  Expression.parse
    (Apply
       ((Lambda ("x",
           (Apply ((Lambda ("y", (Expression.unparse _I))),
              (Apply ((Var "x"), (Var "x"))))))),
       (Expression.unparse _Delta)))
  

