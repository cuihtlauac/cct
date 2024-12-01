(**************************************************************************)
(*                                                                        *)
(*                          The Lambda Library                            *)
(*                                                                        *)
(*                              Gérard Huet                               *)
(*                                                                        *)
(* ©2004 Institut National de Recherche en Informatique et en Automatique *)
(**************************************************************************)
(*****  Test Suite  *****)
(*****  1.  Syntax  *****)
#load "util.cmo";;
#load "term.cmo";;
#load "expression.cmo";;
#load "lambda_.cmo";;
open Util

open Term

open Expression

open Lambda_

(* Uncomment for "machine language" printing of terms
open Format;

(* machine language format *)
value rec print_term t = printer True t
where rec printer flag = fun
 [ Ref n   -> printf "%s" (string_of_int n)
 | App u v ->
   let pr_app u v = do { printer False u; printf " "; printer True v }
   in if flag then do { printf "("; pr_app u v; printf ")" }
      else pr_app u v
 | Abs t   -> do { printf "^"; print_term t }
 ];
*)
(* alpha conversion is implicit *)
let _ =
  assert
    ((Expression.parse
        (Apply
           ((Apply
               ((Lambda ("x",
                   (Lambda ("y",
                      (Apply ((Var "x"),
                         (Apply ((Var "y"), (Lambda ("x", (Var "x"))))))))))),
               (Lambda ("u", (Apply ((Var "u"), (Var "u"))))))),
           (Lambda ("v", (Lambda ("w", (Var "v"))))))))
       =
       (Expression.parse
          (Apply
             ((Apply
                 ((Lambda ("x0",
                     (Lambda ("x1",
                        (Apply ((Var "x0"),
                           (Apply ((Var "x1"), (Lambda ("x2", (Var "x2"))))))))))),
                 (Lambda ("x0", (Apply ((Var "x0"), (Var "x0"))))))),
             (Lambda ("x0", (Lambda ("x1", (Var "x0")))))))))

let _ =
  assert
    ((match Expression.parse
              (Lambda ("u",
                 (Lambda ("z",
                    (Lambda ("y",
                       (Lambda ("x",
                          (Lambda ("x'",
                             (Apply
                                ((Apply
                                    ((Apply ((Apply ((Var "x"), (Var "x'"))),
                                        (Var "y"))),
                                    (Var "z"))),
                                (Var "u")))))))))))))
      with
      | Abs (Abs (Abs l)) -> expression [ "y"; "z" ] l
      | _ -> fail ()) =
       (Lambda ("x2",
          (Lambda ("x3",
             (Apply
                ((Apply
                    ((Apply ((Apply ((Var "x2"), (Var "x3"))), (Var "y"))),
                    (Var "z"))),
                (Var "u0"))))))))

let _ =
  assert
    (let f =
       Expression.parse
         (Lambda ("x",
            (Lambda ("y",
               (Apply ((Var "y"),
                  (Lambda ("z", (Apply ((Var "x"), (Var "z")))))))))))
     and x = Expression.parse (Lambda ("z", (Var "z")))
     in
       (match f with | Abs body -> subst x body | _ -> fail ()) =
         (Expression.parse
            (Lambda ("y",
               (Apply ((Var "y"),
                  (Lambda ("z",
                     (Apply ((Lambda ("u", (Var "u"))), (Var "z")))))))))))

(*****  2.  Examples  *****)
;;
#load "examples.cmo";;
#load "arith.cmo";;
#load "arith1.cmo";;
#load "recursion.cmo";;
open Examples

open Arith

open Arith1

open Recursion

type quadtree = | Q | Q4 of (quadtree * quadtree * quadtree * quadtree)

let quad n = eval_nat (fun t -> Q4 ((t, t, t, t))) Q (church n)

let _ =
  assert
    ((quad 3) =
       (Q4
          (((Q4
               (((Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q))),
                 (Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q)))))),
            (Q4
               (((Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q))),
                 (Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q)))))),
            (Q4
               (((Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q))),
                 (Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q)))))),
            (Q4
               (((Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q))),
                 (Q4 ((Q, Q, Q, Q))), (Q4 ((Q, Q, Q, Q))))))))))

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply
              ((Apply ((Expression.unparse _Add), (Expression.unparse _Two))),
              (Expression.unparse _Two)))))
       = 4)

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply
              ((Apply ((Expression.unparse _Mult),
                  (Expression.unparse _Five))),
              (Expression.unparse _Five)))))
       = 25)

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply
              ((Apply ((Expression.unparse _Exp),
                  (Expression.unparse _Three))),
              (Expression.unparse _Five)))))
       = 243)

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply ((Expression.unparse _Fact), (Expression.unparse _Three)))))
       = 6)

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply ((Expression.unparse _Fib), (Expression.unparse _Five)))))
       = 8)

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply ((Expression.unparse _Pred), (Expression.unparse _Five)))))
       = 4)

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply ((Expression.unparse _Ack), (Expression.unparse _Two)))))
       = 7)

let _ =
  assert
    (let _L = list [ 1; 2; 3 ]
     in
       (normal_nat
          (Expression.parse
             (Apply ((Expression.unparse _Length), (Expression.unparse _L)))))
         = 3)

let _ =
  assert
    ((normal_list
        (Expression.parse
           (Apply ((Expression.unparse _Range), (Expression.unparse _Four)))))
       = [ 1; 2; 3; 4 ])

let _ =
  assert
    ((normal_list
        (Expression.parse
           (Apply
              ((Apply ((Expression.unparse _Map), (Expression.unparse _Fact))),
              (Apply ((Expression.unparse _Range),
                 (Expression.unparse _Four)))))))
       = [ 1; 2; 6; 24 ])

let _ =
  assert
    ((normal_nat
        (Expression.parse
           (Apply ((Expression.unparse _Fact'), (Expression.unparse _Three)))))
       = 6)

let _ =
  assert
    ((normal_list
        (Expression.parse
           (Apply ((Expression.unparse _Fst),
              (Apply
                 ((Apply ((Expression.unparse _Partition),
                     (Apply ((Expression.unparse _Geq),
                        (Expression.unparse _Two))))),
                 (Apply ((Expression.unparse _Range),
                    (Expression.unparse _Four)))))))))
       = [ 1; 2 ])

let _ =
  assert
    (let _L = list [ 3; 2; 5; 1 ]
     in
       (normal_list
          (Expression.parse
             (Apply ((Expression.unparse _Quicksort),
                (Expression.unparse _L)))))
         = [ 1; 2; 3; 5 ])

(* (27s) *)
let _ =
  assert
    (let _L = list [ 3; 2; 5; 1 ]
     in
       (applicative_list
          (Expression.parse
             (Apply ((Expression.unparse _Quicksort),
                (Expression.unparse _L)))))
         = [ 1; 2; 3; 5 ])

(* (2s) *)
let _ =
  assert
    (let _One' =
       Expression.parse
         (Apply ((Expression.unparse _Succ'), (Expression.unparse _Zero')))
     in
       (nf
          (Expression.parse
             (Apply ((Expression.unparse _Pred'), (Expression.unparse _One')))))
         = _Zero')

let _ =
  assert
    ((normal_nat_rec
        (Expression.parse
           (Apply
              ((Apply ((Expression.unparse _Plus),
                  (Expression.unparse _Nat2))),
              (Expression.unparse _Nat2)))))
       = 4)

let _ =
  assert
    ((normal_nat_rec
        (Expression.parse
           (Apply
              ((Apply ((Expression.unparse _Times),
                  (Expression.unparse _Nat5))),
              (Expression.unparse _Nat3)))))
       = 15)

let _ =
  assert
    ((normal_nat_rec
        (Expression.parse
           (Apply
              ((Apply ((Expression.unparse _Power),
                  (Expression.unparse _Nat3))),
              (Expression.unparse _Nat3)))))
       = 27)

let _ =
  assert
    ((normal_nat_rec
        (Expression.parse
           (Apply ((Expression.unparse _Fact''), (Expression.unparse _Nat3)))))
       = 6)

let _ = assert ((godel _Delta) = 88)

let _ = assert (((godel _Omega) = 31328) && (_Omega = (ungodel 31328)))

(* Caution : truncation provokes Error:
   Integer literal exceeds the range of representable integers of type int

assert (godel _Fix = 6941718342796165477078794502929179108365127687513804648);
*)
let _ = assert ((kleene _Delta) = (church (godel _Delta)))

(*****  3.  Beta reduction  *****)
;;
#load "reduction.cmo";;
open Reduction

let _ =
  assert
    ((dom
        (Expression.parse
           (Lambda ("x",
              (Apply ((Var "x"),
                 (Lambda ("y", (Apply ((Var "x"), (Var "y")))))))))))
       =
       [ []; [ F ]; [ F; A L ]; [ F; A R ]; [ F; A R; F ];
         [ F; A R; F; A L ]; [ F; A R; F; A R ] ])

let _ =
  assert
    (red
       (Expression.parse
          (Apply ((Expression.unparse _Omega),
             (Apply ((Expression.unparse _Succ), (Expression.unparse _Zero))))))
       (Expression.parse
          (Apply ((Expression.unparse _Omega), (Expression.unparse _One)))))

let _ =
  assert
    (red
       (Expression.parse
          (Apply ((Expression.unparse _Fix), (Expression.unparse _K))))
       (Expression.parse
          (Apply ((Expression.unparse _K),
             (Apply ((Expression.unparse _Fix), (Expression.unparse _K)))))))

let _ =
  assert
    (conv
       (Expression.parse
          (Apply ((Expression.unparse _Y), (Expression.unparse _K))))
       (Expression.parse
          (Apply ((Expression.unparse _K),
             (Apply ((Expression.unparse _Y), (Expression.unparse _K)))))))

let _ =
  assert
    ((compute_nat
        (normalise
           (Expression.parse
              (Apply
                 ((Apply ((Expression.unparse _Add),
                     (Expression.unparse _Two))),
                 (Expression.unparse _Two))))))
       = 4)

let _ =
  assert
    ((List.length
        (normal_sequence
           (Expression.parse
              (Apply ((Expression.unparse _Fact''),
                 (Expression.unparse _Three))))))
       = 191)

let _ =
  assert
    ((List.length
        (normal_sequence
           (Expression.parse
              (Apply ((Expression.unparse _Fact),
                 (Expression.unparse _Three))))))
       = 325)

let _ =
  assert
    ((let t =
        Expression.parse
          (Lambda ("u",
             (Apply ((Lambda ("z", (Apply ((Var "z"), (Var "z"))))),
                (Lambda ("y", (Apply ((Lambda ("x", (Var "y"))), (Var "u")))))))))
      and seq = [ [ F ]; [ F ] ]
      and r = [ F; A R; F ]
      in (* ________ *) trace_residuals (t, [ r ]) seq) =
       ((Expression.parse
           (Lambda ("u",
              (Apply
                 ((Lambda ("x",
                     (Lambda ("y",
                        (Apply ((Lambda ("w", (Var "y"))), (Var "u"))))))),
                 (Var "u")))))),
        [ [ F ]; [ F; A L; F; F ] ]))

(*   _________________    ^
                     ________            ^  *)
(*****  4.  Derivations  *****)
;;
#load "redexes.cmo";;
open Redexes

let _ =
  assert
    ((msubst (MAbs (MRef 0)) (MAbs (MApp (false, (MRef 0), (MRef 1))))) =
       (MAbs (MApp (false, (MRef 0), (MAbs (MRef 0))))))

;;
#load "cube.cmo";;
open Cube

let _ =
  assert
    ((marks (mark "[y](#[x1,x2](#[z]x2 y) y)")) = [ [ F ]; [ F; A L; F; F ] ])

let r1 = mark "[y](#[x]x ([x]x y))"
and r2 = mark "[y]([x]x (#[x]x y))"
and e = mark "[y](#[x]x y)"

let _ = assert (((derive r1 r2) = e) && ((derive r2 r1) = e))

;;
#load "derivation.cmo";;
open Derivation

let t =
  Expression.parse
    (Lambda ("x",
       (Apply ((Expression.unparse _I),
          (Apply ((Expression.unparse _I), (Var "x")))))))

let d1 = Der ((t, [ r1 ]))
and d2 = Der ((t, [ r2 ]))

let _ = assert ((end_term d1) = (end_term d2))

let _ = assert (not (equiv d1 d2))

let t =
  Expression.parse
    (Lambda ("u1",
       (Apply ((Lambda ("z", (Apply ((Var "z"), (Var "z"))))),
          (Lambda ("y", (Apply ((Lambda ("x", (Var "y"))), (Var "u1")))))))))
and s = [ [ F; A R; F ]; [ F ] ]

let _ =
  assert
    ((sder (t, s)) =
       (Der
          ((t,
            (List.map mark
               [ "[x]([y](y y) [z](#[u]z x))"; "[x](#[y](y y) [z]z)" ])))))

(*****  5.  Developments  *****)
;;
#load "develop.cmo";;
open Develop

let e1 = mark "[u]([z](z z) [y](#[x]y u))"
and r1 = mark "[u](#[z](z z) [y]([x]y u))"

let e2 = derive e1 r1

let _ = assert (e2 = (mark "[u]([x1](#[x2]x1 u) [x1](#[x2]x1 u))"))

let r2 = mark "[u](#[x1]([x2]x1 u) [x1]([x2]x1 u))"

let e3 = derive e2 r2

let _ = assert (e3 = (mark "[u](#[x1,x2](#[x3]x2 u) u)"))

let d1 = Res ((e1, [ r1; r2 ]))

let _ = assert (e3 = (end_res d1))

let _ = assert (not (is_development d1))

let e'1 = mark "[u](#[z](z z) [y](#[x]y u))"

let e'2 = derive e'1 r1

let _ = assert (e'2 = (mark "[u]([x1](#[x2]x1 u) [x1](#[x2]x1 u))"))

let r'2 = mark "[u]([x1](#[x2]x1 u) [x1]([x2]x1 u))"

let e'3 = derive e'2 r'2

let _ = assert (e'3 = (mark "[u]([x1]x1 [x1](#[x2]x1 u))"))

let d2 = Res ((e'1, [ r1; r'2 ]))

let _ = assert (is_development d2)

let _ = assert (not (is_complete_development d2))

let d3 = Res ((e'1, [ r1; r'2; e'3 ]))

let _ = assert (is_development d3)

let _ = assert (is_complete_development d3)

let e = mark "[u](#[z](z z z) [y](#[x](x y) u))"

let _ = assert ((bound e) = 12)

let _ = assert (decreasing (set_weight e))

(*****  6.  Standardisation  *****)
;;
#load "standard.cmo";;
open Standard

let t =
  Expression.parse
    (Apply ((Lambda ("x", (Apply ((Expression.unparse _I), (Var "x"))))),
       (Apply ((Expression.unparse _I), (Expression.unparse _K)))))

let u1 = [ A L; F ]
and (* -> t1 = (I (I K)) *) u2 = [ A R ]
and (* -> t2 = (I K)     *) u3 = []

(* -> t3 = K         *)
let _ = assert (is_standard_seq t [ u1; u2 ])

let _ = assert (not (is_standard_seq t [ u1; u2; u3 ]))

let _ =
  assert
    (let t =
       Expression.parse
         (Apply ((Expression.unparse _Fact), (Expression.unparse _Two)))
     in is_standard_seq t (normal_sequence t))

(* costly *)
let t =
  Expression.parse
    (Apply ((Lambda ("x", (Expression.unparse _I))),
       (Apply ((Expression.unparse _I), (Expression.unparse _I)))))
and e = mark "(#[x][u]u ([u]u [u]u))"
and e' = mark "(#[x][u]u (#[u]u [u]u))"

let d = Der ((t, [ e ]))
and d' = Der ((t, [ e' ]))

let _ = assert (equiv d d')

let _ = assert (((marks e) = [ [] ]) && ((marks e') = [ []; [ A R ] ]))

let _ =
  assert (let u = [ A R ] in (is_relevant d' u) && (not (is_relevant d u)))

(*****  7.  Separation  *****)
;;
#load "eta.cmo";;
#load "bohm.cmo";;
open Eta

open Bohm

let loop =
  Expression.parse
    (Apply ((Expression.unparse _Y),
       (Lambda ("x", (Lambda ("y", (Apply ((Var "y"), (Var "x")))))))))

let bt1 = approximate loop

let bt2 =
  match bt1 with
  | Hnf ((n, _, [ Future t ])) -> approx [ n ] t
  | _ -> fail ()

let _ = assert (bt1 = bt2)

(* loop has the infinite Bohm tree b solution of b=[x](x b) :
   [x1](x1 [x2](x2 [x3](x3 [x4](x4 ... ))))  *)
let bt1 = approximate _J

let bt2 =
  match bt1 with
  | Hnf ((2, _, [ Future bt ])) -> approx [ 2 ] bt
  | _ -> fail ()

let bt3 =
  match bt2 with
  | Hnf ((1, _, [ Future bt ])) -> approx [ 1; 2 ] bt
  | _ -> fail ()

let bt4 =
  match bt3 with
  | Hnf ((1, _, [ Future bt ])) -> approx [ 1; 1; 2 ] bt
  | _ -> fail ()

let _ = assert (bt4 = bt3)

(* _J has the infinite Bohm tree  [x1,x2](x1 [x3](x2 [x4](x3 ... ))) *)
let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("x",
            (Apply ((Var "x"),
               (Lambda ("y", (Apply ((Var "x"), (Var "y")))))))))
     in
       ((access t (Path [])) =
          (let s = Abs (App ((Ref 1), (Ref 0)))
           in ((Hnf ((1, (Index ((0, 1))), [ Future s ]))), true, [])))
         &&
         (((access t (Path [ 1 ])) =
             ((Hnf ((1, (Index ((1, 1))), [ Future (Ref 0) ]))), true,
              [ Present 1 ]))
            &&
            (((access t (Path [ 1; 1 ])) =
                ((Hnf ((0, (Index ((1, 1))), []))), false,
                 [ Present 1; Present 1 ]))
               &&
               ((access t (Path [ 1; 2 ])) =
                  ((Hnf ((0, (Index ((1, 2))), []))), false,
                   [ Present 1; Present 1 ])))))

let _ =
  assert
    (((tuple 3) =
        (Expression.parse
           (Lambda ("x1",
              (Lambda ("x2",
                 (Lambda ("x3",
                    (Lambda ("x4",
                       (Apply
                          ((Apply ((Apply ((Var "x4"), (Var "x1"))),
                              (Var "x2"))),
                          (Var "x3")))))))))))))
       && (((tuple 2) = _Pair) && ((tuple 0) = _I)))

let _ =
  assert (((pi 1 1) = _I) && (((pi 1 2) = _True) && ((pi 2 2) = _False)))

let _ = assert ((k_ 1) = _K)

let _ = assert ((project _Y (semi_sep _Y)) = _I)

let _ =
  assert
    (let context = separate (_I, _Pair) (Path [])
     in separates context (_I, _Pair))

let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("u",
            (Apply ((Apply ((Var "u"), (Expression.unparse _I))),
               (Apply ((Apply ((Var "u"), (Expression.unparse _I))),
                  (Expression.unparse _I)))))))
     and s =
       Expression.parse
         (Lambda ("u",
            (Apply ((Apply ((Var "u"), (Expression.unparse _I))),
               (Apply ((Apply ((Var "u"), (Var "u"))),
                  (Expression.unparse _I)))))))
     and p = Path [ 2; 1 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("u",
            (Lambda ("v",
               (Apply ((Var "v"),
                  (Lambda ("w", (Apply ((Var "u"), (Var "w")))))))))))
     and s =
       Expression.parse
         (Lambda ("u",
            (Lambda ("v",
               (Apply ((Var "v"),
                  (Lambda ("w", (Apply ((Var "u"), (Var "u")))))))))))
     and p = Path [ 1; 1 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    (let t = Expression.parse (Lambda ("u", (Apply ((Var "u"), (Var "u")))))
     and s =
       Expression.parse
         (Lambda ("u", (Apply ((Var "u"), (Lambda ("v", (Var "v")))))))
     and p = Path [ 1 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    (let t = Expression.parse (Lambda ("u", (Apply ((Var "u"), (Var "u")))))
     and s =
       Expression.parse
         (Lambda ("u",
            (Apply ((Var "u"),
               (Lambda ("v", (Lambda ("w", (Apply ((Var "w"), (Var "v")))))))))))
     and p = Path [ 1 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("u",
            (Apply
               ((Apply ((Var "u"),
                   (Apply ((Apply ((Var "u"), (Var "u"))), (Var "u"))))),
               (Var "u")))))
     and s =
       Expression.parse
         (Lambda ("u",
            (Apply
               ((Apply ((Var "u"),
                   (Apply ((Apply ((Var "u"), (Var "u"))),
                      (Lambda ("u",
                         (Lambda ("v",
                            (Lambda ("w",
                               (Apply ((Apply ((Var "w"), (Var "u"))),
                                  (Var "v"))))))))))))),
               (Var "u")))))
     and p = Path [ 1; 2 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("u",
            (Lambda ("v",
               (Apply ((Var "u"),
                  (Lambda ("w", (Apply ((Var "u"), (Var "w")))))))))))
     and s =
       Expression.parse
         (Lambda ("u",
            (Lambda ("v",
               (Apply ((Var "u"),
                  (Lambda ("w", (Apply ((Var "u"), (Var "u")))))))))))
     and p = Path [ 1; 1 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("x",
            (Apply ((Var "x"),
               (Lambda ("y", (Apply ((Var "x"), (Var "y")))))))))
     and s =
       Expression.parse
         (Lambda ("x",
            (Lambda ("u",
               (Apply
                  ((Apply ((Var "x"),
                      (Lambda ("y",
                         (Lambda ("z",
                            (Lambda ("t",
                               (Apply
                                  ((Apply ((Apply ((Var "x"), (Var "y"))),
                                      (Var "z"))),
                                  (Var "z"))))))))))),
                  (Var "u")))))))
     and p = Path [ 1; 3 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    (let context = separate (_S, _Fix) (Path [])
     in separates context (_S, _Fix))

let _ =
  assert
    (let context = separate (_Fix, _S) (Path [])
     in separates context (_Fix, _S))

let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("x1",
            (Lambda ("x2",
               (Lambda ("x3", (Apply ((Var "x1"), (Expression.unparse _I))))))))) in
     let context = separate (t, _Fix) (Path [])
     in separates context (t, _Fix))

let _ =
  assert
    (let t =
       Expression.parse
         (Lambda ("u",
            (Apply ((Var "u"),
               (Lambda ("v",
                  (Apply ((Var "v"),
                     (Apply ((Apply ((Var "u"), (Var "u"))), (Var "u")))))))))))
     and s =
       Expression.parse
         (Lambda ("u",
            (Apply ((Var "u"),
               (Lambda ("v",
                  (Apply ((Var "v"),
                     (Apply ((Apply ((Var "u"), (Var "u"))),
                        (Lambda ("u",
                           (Lambda ("v",
                              (Lambda ("w",
                                 (Apply ((Apply ((Var "w"), (Var "u"))),
                                    (Var "v")))))))))))))))))))
     and p = Path [ 1; 1; 2 ] in
     let context = separate (t, s) p in separates context (t, s))

let _ =
  assert
    ((bohm
        (_Delta,
         (Expression.parse
            (Lambda ("x",
               (Lambda ("y",
                  (Apply ((Apply ((Var "x"), (Var "y"))), (Var "y"))))))))))
       = [ tuple 2; tuple 3; pi 1 2; pi 1 1; pi 1 1; pi 4 5; pi 5 5 ])

let _ = assert ((bohm (_I, _Pair)) = [ pi 3 4; pi 1 1; pi 4 4 ])

let _ = assert ((bohm (_Zero, _One)) = [ pi 3 3; pi 1 2 ])

let _ = assert ((bohm (_I, _Y)) = [ pi 2 3; pi 1 2; pi 1 2; pi 1 1 ])

let _ =
  assert ((bohm (_S, _Fix)) = [ pi 3 4; pi 1 2; pi 1 2; pi 1 2; pi 1 1 ])

let _ =
  assert
    ((bohm
        ((Expression.parse
            (Lambda ("u",
               (Lambda ("v",
                  (Apply ((Var "v"),
                     (Lambda ("w", (Apply ((Var "u"), (Var "w")))))))))))),
         (Expression.parse
            (Lambda ("u",
               (Lambda ("v",
                  (Apply ((Var "v"),
                     (Lambda ("w", (Apply ((Var "u"), (Var "u"))))))))))))))
       = [ tuple 1; pi 1 1; tuple 2; pi 1 1; pi 1 1; pi 4 4; pi 3 4 ])

let _ =
  assert
    ((bohm
        ((Expression.parse
            (Lambda ("u",
               (Apply
                  ((Apply ((Var "u"),
                      (Apply ((Apply ((Var "u"), (Var "u"))), (Var "u"))))),
                  (Var "u")))))),
         (Expression.parse
            (Lambda ("u",
               (Apply
                  ((Apply ((Var "u"),
                      (Apply ((Apply ((Var "u"), (Var "u"))),
                         (Lambda ("u",
                            (Lambda ("v",
                               (Lambda ("w",
                                  (Apply ((Apply ((Var "w"), (Var "u"))),
                                     (Var "v"))))))))))))),
                  (Var "u"))))))))
       =
       [ tuple 3; pi 1 1; pi 1 3; pi 1 1; pi 2 3; pi 1 1; pi 1 1; pi 5 5;
         pi 4 5 ])

let _ =
  assert
    (bohm_check
       ((Expression.parse
           (Lambda ("x", (Apply ((Apply ((Var "x"), (Var "x"))), (Var "x")))))),
        (Expression.parse (Lambda ("x", (Apply ((Var "x"), (Var "x"))))))))

let _ =
  assert
    (bohm_check
       ((Expression.parse (Lambda ("x", (Apply ((Var "x"), (Var "x")))))),
        (Expression.parse
           (Lambda ("x", (Apply ((Apply ((Var "x"), (Var "x"))), (Var "x"))))))))

let _ =
  assert
    (bohm_check
       ((Expression.parse
           (Lambda ("x",
              (Lambda ("y",
                 (Apply ((Apply ((Apply ((Var "x"), (Var "x"))), (Var "x"))),
                    (Var "x")))))))),
        (Expression.parse (Lambda ("x", (Apply ((Var "x"), (Var "x"))))))))

let _ =
  assert
    (bohm_check
       ((Expression.parse (Lambda ("x", (Apply ((Var "x"), (Var "x")))))),
        (Expression.parse
           (Lambda ("x",
              (Lambda ("y",
                 (Apply ((Apply ((Apply ((Var "x"), (Var "x"))), (Var "x"))),
                    (Var "x"))))))))))


;;
