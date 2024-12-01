(**************************************************************************)
(*                                                                        *)
(*                          The Lambda Library                            *)
(*                                                                        *)
(*                              Gérard Huet                               *)
(*                                                                        *)
(* ©2002 Institut National de Recherche en Informatique et en Automatique *)
(**************************************************************************)
open Util
  
open Term
  
open Expression
  
open Lambda_
  
open Examples
  
open Arith
  
(*******************************************************************)
(* Recursive naturals                                              *)
(*******************************************************************)
(* nat = !A. (nat->A)->A->A *)
(* Natural numbers a la Scott *)
let _Zero = Expression.parse (Lambda ("s", (Lambda ("z", (Var "z")))))
and (* Same as for Church *) _Add1 =
  Expression.parse
    (Lambda ("n",
       (Lambda ("s", (Lambda ("z", (Apply ((Var "s"), (Var "n")))))))))
  
let scott n =
  let add1 _C =
    nf
      (Expression.parse
         (Apply ((Expression.unparse _Add1), (Expression.unparse _C))))
  in iter add1 n _Zero
  
(* Numbers *)
let _Nat1 = scott 1
and _Nat2 = scott 2
  
let _Nat3 = scott 3
and _Nat4 = scott 4
and _Nat5 = scott 5
  
let _Sub1 =
  Expression.parse
    (Lambda ("n",
       (Apply ((Apply ((Var "n"), (Expression.unparse _I))),
          (Expression.unparse _Zero)))))
  
(* Semantics of a normal natural in a given interpretation *)
let eval_nat_rec iter init =
  let rec eval_rec =
    function
    | Abs (Abs t) -> (* [s,z]t *)
        (match t with
         | (* z *) Ref 0 -> init
         | (* succ s *) App ((Ref 1), s) -> iter (eval_rec s)
         | _ -> error "Not a normal natural")
    | _ -> error "Not a normal natural"
  in eval_rec
  
(* normal_nat_rec : term -> int *)
let normal_nat_rec t = eval_nat_rec succ 0 (nf t)
  
(* Test to 0 *)
let _Eq0 =
  Expression.parse
    (Lambda ("n",
       (Apply
          ((Apply ((Var "n"),
              (Apply ((Expression.unparse _K), (Expression.unparse _False))))),
          (Expression.unparse _True)))))
  
(* Recursion on natural numbers
   Recnat : nat -> (nat->A->A) -> A -> A 
   Recnat Zero s z = z
   Recnat (Add1 n) s z = (s n (Recnat n s z)) *)
let _Recnat =
  Expression.parse
    (Lambda ("n",
       (Lambda ("s",
          (Lambda ("z",
             (Apply
                ((Lambda ("iota",
                    (Apply
                       ((Lambda ("rho",
                           (Apply
                              ((Apply ((Apply ((Var "n"), (Var "rho"))),
                                  (Var "iota"))),
                              (Var "rho"))))),
                       (Lambda ("m",
                          (Lambda ("r",
                             (Apply ((Apply ((Var "s"), (Var "m"))),
                                (Apply
                                   ((Apply ((Apply ((Var "m"), (Var "r"))),
                                       (Var "iota"))),
                                   (Var "r"))))))))))))),
                (Lambda ("x", (Var "z")))))))))))
  
(* (Plus (Add1 n) m) = (Add1 (Plus n m))
   (Plus Zero     m) = m                *)
let _Plus =
  Expression.parse
    (Lambda ("n",
       (Lambda ("m",
          (Apply
             ((Apply ((Apply ((Expression.unparse _Recnat), (Var "n"))),
                 (Lambda ("n",
                    (Lambda ("p",
                       (Apply ((Expression.unparse _Add1), (Var "p"))))))))),
             (Var "m")))))))
  
(* normal_nat_rec<<(!Plus !Nat2 !Nat2)>> = 4; *)
(* (Times (Add1 n) m) = (Plus m (Times n m))
   (Times Zero     m) = Zero                *)
let _Times =
  Expression.parse
    (Lambda ("n",
       (Lambda ("m",
          (Apply
             ((Apply ((Apply ((Expression.unparse _Recnat), (Var "n"))),
                 (Lambda ("n",
                    (Lambda ("p",
                       (Apply
                          ((Apply ((Expression.unparse _Plus), (Var "m"))),
                          (Var "p"))))))))),
             (Expression.unparse _Zero)))))))
  
(* normal_nat_rec<<(!Times !Nat5 !Nat3)>> = 15; *)
(* (Power n (Add1 m)) = (Times n (Power n m))
   (Power n Zero)     = Nat1               *)
let _Power =
  Expression.parse
    (Lambda ("n",
       (Lambda ("m",
          (Apply
             ((Apply ((Apply ((Expression.unparse _Recnat), (Var "m"))),
                 (Lambda ("m",
                    (Lambda ("p",
                       (Apply
                          ((Apply ((Expression.unparse _Times), (Var "n"))),
                          (Var "p"))))))))),
             (Expression.unparse _Nat1)))))))
  
(* normal_nat_rec<<(!Power !Nat3 !Nat3)>> = 27; *)
(* (Fact (Add1 n)) = (Times (Add1 n) (Fact n))
   (Fact zero)     = Nat1                     *)
let _Fact'' =
  Expression.parse
    (Lambda ("n",
       (Apply
          ((Apply ((Apply ((Expression.unparse _Recnat), (Var "n"))),
              (Lambda ("n",
                 (Lambda ("p",
                    (Apply
                       ((Apply ((Expression.unparse _Times),
                           (Apply ((Expression.unparse _Add1), (Var "n"))))),
                       (Var "p"))))))))),
          (Expression.unparse _Nat1)))))
  

