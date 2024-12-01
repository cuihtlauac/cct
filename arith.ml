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
  
(*******************************************************************)
(* Computability theory : Encoding primitive recursive functionals *)
(*******************************************************************)
(************)
(* Booleans *)
(************)
(* Bool *)
let _True = Expression.parse (Lambda ("x", (Lambda ("y", (Var "x")))))
and (* same as _K *) _False =
  Expression.parse (Lambda ("x", (Lambda ("y", (Var "y")))))
and (* conv <<(!K !I)>> *) _Cond =
  Expression.parse
    (Lambda ("p",
       (Lambda ("x",
          (Lambda ("y", (Apply ((Apply ((Var "p"), (Var "x"))), (Var "y")))))))))
  
(* Pairs *)
let _Pair =
  Expression.parse
    (Lambda ("x",
       (Lambda ("y",
          (Lambda ("p", (Apply ((Apply ((Var "p"), (Var "x"))), (Var "y")))))))))
and (* conv <<[x,y,p](!Cond p x y)>> *) _Fst =
  Expression.parse
    (Lambda ("p", (Apply ((Var "p"), (Expression.unparse _True)))))
and _Snd =
  Expression.parse
    (Lambda ("p", (Apply ((Var "p"), (Expression.unparse _False)))))
  
(* Nat : Church's natural numbers *)
let _Zero = Expression.parse (Lambda ("s", (Lambda ("z", (Var "z")))))
and (* same as _False *) _Succ =
  Expression.parse
    (Lambda ("n",
       (Lambda ("s",
          (Lambda ("z",
             (Apply ((Var "s"),
                (Apply ((Apply ((Var "n"), (Var "s"))), (Var "z")))))))))))
  
(* Church *)
let church n =
  let s _C =
    nf
      (Expression.parse
         (Apply ((Expression.unparse _Succ), (Expression.unparse _C))))
  in iter s n _Zero
  
(* Numbers *)
let _One = church 1
and _Two = church 2
and _Three = church 3
and _Four = church 4
and _Five = church 5
  
(* Church's naturals are functional iterators i.e. for loops *)
let eval_nat iter init =
  function
  | Abs (Abs t) -> (* [s,z]t *)
      let rec eval_rec =
        (function
         | (* z *) Ref 0 -> init
         | (* (s u) *) App ((Ref 1), u) -> iter (eval_rec u)
         | _ -> error "Not a normal church natural")
      in eval_rec t
  | _ -> error "Not a normal church natural"
  
(* Some examples of use of eval_nat.

value roman = eval_nat (fun s -> "|" ! s) "";
type quadtree = [ Q | Q4 of (quadtree * quadtree * quadtree * quadtree) ];
value quad n = eval_nat (fun t -> Q4(t,t,t,t)) Q (church n);
*)
(* Standard interpretation *)
let compute_nat = eval_nat succ 0
  
(* normal_nat : term -> int *)
let normal_nat n = compute_nat (nf n)
  
(* (eval_nat f x (church n)) is equivalent to (iter f n x) *)
(* Null : Test to 0 *)
let _Null =
  Expression.parse
    (Lambda ("n",
       (Apply
          ((Apply ((Var "n"),
              (Apply ((Expression.unparse _K), (Expression.unparse _False))))),
          (Expression.unparse _True)))))
  
(* Addition is composition *)
let _Add =
  Expression.parse
    (Lambda ("m",
       (Lambda ("n",
          (Lambda ("s",
             (Lambda ("z",
                (Apply ((Apply ((Var "m"), (Var "s"))),
                   (Apply ((Apply ((Var "n"), (Var "s"))), (Var "z")))))))))))))
  
(* normal_nat<<(!Add !Two !Two)>> = 4; *)
(* Remark. There are many possible encodings of natural numbers in term.
For a given encoding, there are many algorithms computing extensionally the
same function. For instance, here is another successor algorithm, which
normalizes its result in applicative order: *)
let _Succv =
  Expression.parse
    (Lambda ("n",
       (Lambda ("s",
          (Lambda ("z",
             (Apply ((Apply ((Var "n"), (Var "s"))),
                (Apply ((Var "s"), (Var "z")))))))))))
  
(* Another addition algorithm : <<[m,n](m !Succ n)>> .
Still another one :             <<[m,n](m !Succ [s,z](n s z))>>
The applicative version: *)
let _Addv =
  Expression.parse
    (Lambda ("m",
       (Lambda ("n",
          (Apply ((Apply ((Var "m"), (Expression.unparse _Succv))),
             (Lambda ("s",
                (Lambda ("z",
                   (Apply ((Apply ((Var "n"), (Var "s"))), (Var "z")))))))))))))
  
(* Other versions obtainable by interchanging m and n, of course *)
(* Multiplication is composition *)
let _Mult = _B
  
(* normal_nat<<(!Mult !Five !Five)>> = 25; *)
(* Another multiplication algorithm : <<[m,n](m (!Add n) !Zero)>> *)
(* Exponentiation is the tranposed of application *)
let _Exp =
  Expression.parse
    (Lambda ("m", (Lambda ("n", (Apply ((Var "n"), (Var "m")))))))
  
(* normal_nat<<(!Exp !Three !Five)>> = 243; *)
(* Another exponentiation algorithm : <<[m,n](n (!Mult m) !One)>> *)
(* Primitive recursion *)
(* We iterate the computation on the pair (n,fact n) *)
let _Fact =
  Expression.parse
    (Apply
       ((Lambda ("loop",
           (Lambda ("n",
              (Apply ((Expression.unparse _Snd),
                 (Apply ((Apply ((Var "n"), (Var "loop"))),
                    (Apply
                       ((Apply ((Expression.unparse _Pair),
                           (Expression.unparse _Zero))),
                       (Expression.unparse _One))))))))))),
       (Lambda ("p",
          (Apply
             ((Lambda ("n",
                 (Apply ((Apply ((Expression.unparse _Pair), (Var "n"))),
                    (Apply ((Apply ((Expression.unparse _Mult), (Var "n"))),
                       (Apply ((Expression.unparse _Snd), (Var "p"))))))))),
             (Apply ((Expression.unparse _Succ),
                (Apply ((Expression.unparse _Fst), (Var "p")))))))))))
  
(* normal_nat<<(!Fact !Three)>> = 6; *)
(* Fibonacci *)
let _Fib =
  Expression.parse
    (Apply
       ((Lambda ("loop",
           (Lambda ("n",
              (Apply ((Expression.unparse _Snd),
                 (Apply ((Apply ((Var "n"), (Var "loop"))),
                    (Apply
                       ((Apply ((Expression.unparse _Pair),
                           (Expression.unparse _One))),
                       (Expression.unparse _One))))))))))),
       (Lambda ("p",
          (Apply
             ((Lambda ("fib1",
                 (Apply
                    ((Apply ((Expression.unparse _Pair),
                        (Apply
                           ((Apply ((Expression.unparse _Add), (Var "fib1"))),
                           (Apply ((Expression.unparse _Snd), (Var "p"))))))),
                    (Var "fib1"))))),
             (Apply ((Expression.unparse _Fst), (Var "p")))))))))
  
(* normal_nat<<(!Fib !Five)>> = 8; *)
(* Actually, the same idea is used to compute the predecessor *)
(* Pred :  Kleene's predecessor *)
let _Pred =
  Expression.parse
    (Apply
       ((Lambda ("loop",
           (Lambda ("n",
              (Apply ((Expression.unparse _Snd),
                 (Apply ((Apply ((Var "n"), (Var "loop"))),
                    (Apply
                       ((Apply ((Expression.unparse _Pair),
                           (Expression.unparse _Zero))),
                       (Expression.unparse _Zero))))))))))),
       (Lambda ("p",
          (Apply
             ((Lambda ("pred",
                 (Apply
                    ((Apply ((Expression.unparse _Pair),
                        (Apply ((Expression.unparse _Succ), (Var "pred"))))),
                    (Var "pred"))))),
             (Apply ((Expression.unparse _Fst), (Var "p")))))))))
  
(* >= *)
let _Geq =
  Expression.parse
    (Lambda ("m",
       (Lambda ("n",
          (Apply
             ((Apply
                 ((Apply ((Apply ((Var "m"), (Expression.unparse _Pred))),
                     (Var "n"))),
                 (Apply ((Expression.unparse _K),
                    (Expression.unparse _False))))),
             (Expression.unparse _True)))))))
  
(* Going to the full type hierarchy : general arithmetical functions *)
(* Actually, iteration is stronger than primitive recursion if we
   iterate functional values *)
(* Functional iteration *)
let _Iter =
  Expression.parse
    (Lambda ("f",
       (Lambda ("n",
          (Apply ((Apply ((Var "n"), (Var "f"))),
             (Apply ((Var "f"), (Expression.unparse _One)))))))))
  
(* Ackermann's function *)
let ackerman n =
  let rec ack2 =
    function
    | (0, n) -> n + 1
    | (m, 0) -> ack2 ((m - 1), 1)
    | (m, n) -> ack2 ((m - 1), (ack2 (m, (n - 1))))
  in ack2 (n, n)
  
(* ack *)
let _Ack =
  Expression.parse
    (Lambda ("n",
       (Apply
          ((Apply ((Apply ((Var "n"), (Expression.unparse _Iter))),
              (Expression.unparse _Succ))),
          (Var "n")))))
  
(* normal_nat<<(!Ack !Two)>> = 7; *)
(*********************)
(* General recursion *)
(*********************)
(* We now enter the realm of partial recursive functions and functionals *)
(* Curry's fixpoint combinator *)
let _Y =
  Expression.parse
    (Lambda ("f",
       (Apply
          ((Lambda ("x", (Apply ((Var "f"), (Apply ((Var "x"), (Var "x"))))))),
          (Lambda ("x", (Apply ((Var "f"), (Apply ((Var "x"), (Var "x")))))))))))
  
(* Note that (!Y f) conv (f (!Y f)) for every term f *)
(* Turing's fixpoint combinator *)
let _Fix =
  Expression.parse
    (Apply
       ((Lambda ("x",
           (Lambda ("f",
              (Apply ((Var "f"),
                 (Apply ((Apply ((Var "x"), (Var "x"))), (Var "f"))))))))),
       (Lambda ("x",
          (Lambda ("f",
             (Apply ((Var "f"),
                (Apply ((Apply ((Var "x"), (Var "x"))), (Var "f")))))))))))
  
(* Note that now (!Fix f) reduces to (f (!Fix f)) in normal order *)
(* Recursive factorial *)
let _Fact_rec =
  Expression.parse
    (Apply ((Expression.unparse _Fix),
       (Lambda ("fact",
          (Lambda ("n",
             (Apply
                ((Apply
                    ((Apply ((Expression.unparse _Cond),
                        (Apply ((Expression.unparse _Null), (Var "n"))))),
                    (Expression.unparse _One))),
                (Apply ((Apply ((Expression.unparse _Mult), (Var "n"))),
                   (Apply ((Var "fact"),
                      (Apply ((Expression.unparse _Pred), (Var "n")))))))))))))))
  
(* Fact_rec has a wnf, but no vwnf; it has a hnf, but no nf;
   the ML definition of factorial as
   value rec fact n = if n=0 then 1 else n*(fact(n-1))
   is closer to its eta-expansion <<[n](!Fact_rec n)>>; *)
(* Theorem 1. Turing completeness of lambda calculus. *)
(* Every partial recursive function f of k arguments may be represented as
a term tf which is extensionally equal to f, in the sense that for
every naturals n1, ..., nk, f(n1,...,nk) is defined and equal to n
if and only if (tf church(n1) ... church(nk)) has a normal form,
in which case it is equal to church(n). *)
(* Theorem 2. *)
(* Furthermore, if f is a total function, we may choose tf in normal form.
Note that this is not obvious from above, since for instance fact_rec
has no normal form. *)
(* These theorems show that lambda-calculus is Turing-complete. The negative
consequence of this positive fact is that many properties of lambda-calculus
computations become undecidable. See recursion module. *)
(*************************)
(* Other data structures *)
(*************************)
(* We follow the intuition from system F's representation of polymorphism :

   NAT = !A.(A->A)->A->A
   LIST B = !A.(B->A->A)->A->A 
*)
(* Lists *)
let _Nil = Expression.parse (Lambda ("c", (Lambda ("n", (Var "n")))))
and (* same as _Zero *) _Cons =
  Expression.parse
    (Lambda ("x",
       (Lambda ("l",
          (Lambda ("c",
             (Lambda ("n",
                (Apply ((Apply ((Var "c"), (Var "x"))),
                   (Apply ((Apply ((Var "l"), (Var "c"))), (Var "n")))))))))))))
  
(* list : int list -> term *)
let rec list =
  function
  | x :: l ->
      let _Cx = church x
      and _Ll = list l
      in
        Expression.parse
          (Lambda ("c",
             (Lambda ("n",
                (Apply ((Apply ((Var "c"), (Expression.unparse _Cx))),
                   (Apply ((Apply ((Expression.unparse _Ll), (Var "c"))),
                      (Var "n")))))))))
  | [] -> _Nil
  
(* Append *)
let _Append =
  Expression.parse
    (Lambda ("l",
       (Lambda ("l'",
          (Lambda ("c",
             (Lambda ("n",
                (Apply ((Apply ((Var "l"), (Var "c"))),
                   (Apply ((Apply ((Var "l'"), (Var "c"))), (Var "n")))))))))))))
  
(* Another possible definition of append *)
let _Append' =
  Expression.parse
    (Lambda ("l", (Apply ((Var "l"), (Expression.unparse _Cons)))))
  
(* Every list acts like ML's List.fold_right functional *)
let _Fold =
  Expression.parse
    (Lambda ("iter",
       (Lambda ("l",
          (Lambda ("init",
             (Apply ((Apply ((Var "l"), (Var "iter"))), (Var "init")))))))))
  
(* Map *)
let _Map =
  Expression.parse
    (Lambda ("f",
       (Lambda ("l",
          (Apply
             ((Apply ((Var "l"),
                 (Lambda ("x",
                    (Apply ((Expression.unparse _Cons),
                       (Apply ((Var "f"), (Var "x"))))))))),
             (Expression.unparse _Nil)))))))
  
(* Length *)
let _Length =
  Expression.parse
    (Lambda ("l",
       (Apply
          ((Apply ((Var "l"), (Lambda ("x", (Expression.unparse _Succ))))),
          (Expression.unparse _Zero)))))
  
(* let _L = list[1;2;3] in normal_nat<<(!Length !L)>>=3; *)
(* Pi *)
let _Pi =
  Expression.parse
    (Lambda ("l",
       (Apply ((Apply ((Var "l"), (Expression.unparse _Mult))),
          (Expression.unparse _One)))))
  
let eval_list_of_nats =
  function
  | Abs (Abs t) -> (* [c,n]t *)
      let rec lrec =
        (function
         | (* n *) Ref 0 -> []
         | (* (c x l) *) App ((App ((Ref 1), x)), l) ->
             (compute_nat x) :: (lrec l)
         | _ -> error "Not a normal List")
      in lrec t
  | _ -> error "Not a normal List"
  
let normal_list l = eval_list_of_nats (nf l)
  
(* We recall the ML reverse function:
value rev l = rev2 [] l 
where rec rev2 acc = fun
     [ [x::l] -> rev2 [x::acc] l
     | []   -> acc
     ];
*)
let _Rev =
  let _Rev2 =
    Expression.parse
      (Lambda ("l",
         (Apply
            ((Apply ((Var "l"),
                (Lambda ("x",
                   (Lambda ("f",
                      (Lambda ("a",
                         (Apply ((Var "f"),
                            (Apply
                               ((Apply ((Expression.unparse _Cons),
                                   (Var "x"))),
                               (Var "a"))))))))))))),
            (Expression.unparse _I)))))
  in
    Expression.parse
      (Lambda ("l",
         (Apply ((Apply ((Expression.unparse _Rev2), (Var "l"))),
            (Expression.unparse _Nil)))))
  
(* Range *)
let _Range =
  Expression.parse
    (Lambda ("n",
       (Apply ((Expression.unparse _Rev),
          (Apply ((Expression.unparse _Fst),
             (Apply
                ((Apply ((Var "n"),
                    (Lambda ("p",
                       (Apply
                          ((Lambda ("l",
                              (Apply
                                 ((Lambda ("m",
                                     (Apply
                                        ((Apply ((Expression.unparse _Pair),
                                            (Apply
                                               ((Apply
                                                   ((Expression.unparse _Cons),
                                                   (Var "m"))),
                                               (Var "l"))))),
                                        (Apply ((Expression.unparse _Succ),
                                           (Var "m"))))))),
                                 (Apply ((Expression.unparse _Snd),
                                    (Var "p"))))))),
                          (Apply ((Expression.unparse _Fst), (Var "p"))))))))),
                (Apply
                   ((Apply ((Expression.unparse _Pair),
                       (Expression.unparse _Nil))),
                   (Expression.unparse _One)))))))))))
  
(* normal_list<<(!Range !Four)>> = [1; 2; 3; 4]; *)
(* normal_list<<(!Map !Fact (!Range !Four))>> = [1; 2; 6; 24]; *)
(* Fact' :  An unusual definition of factorial *)
let _Fact' =
  Expression.parse
    (Apply ((Apply ((Expression.unparse _B), (Expression.unparse _Pi))),
       (Expression.unparse _Range)))
  
(* normal_nat<<(!Fact' !Three)>> = 6; *)
(* partition p l = (l1,l2) with l1 (resp l2) the elements of l verifying p
   (resp (not p)) *)
let _Partition =
  Expression.parse
    (Lambda ("p",
       (Lambda ("l",
          (Apply
             ((Lambda ("fork",
                 (Apply ((Apply ((Var "l"), (Var "fork"))),
                    (Apply
                       ((Apply ((Expression.unparse _Pair),
                           (Expression.unparse _Nil))),
                       (Expression.unparse _Nil))))))),
             (Lambda ("x",
                (Lambda ("pair",
                   (Apply
                      ((Lambda ("l1",
                          (Apply
                             ((Lambda ("l2",
                                 (Apply
                                    ((Apply ((Apply ((Var "p"), (Var "x"))),
                                        (Apply
                                           ((Apply
                                               ((Expression.unparse _Pair),
                                               (Apply
                                                  ((Apply
                                                      ((Expression.unparse
                                                          _Cons),
                                                      (Var "x"))),
                                                  (Var "l1"))))),
                                           (Var "l2"))))),
                                    (Apply
                                       ((Apply ((Expression.unparse _Pair),
                                           (Var "l1"))),
                                       (Apply
                                          ((Apply
                                              ((Expression.unparse _Cons),
                                              (Var "x"))),
                                          (Var "l2"))))))))),
                             (Apply ((Expression.unparse _Snd), (Var "pair"))))))),
                      (Apply ((Expression.unparse _Fst), (Var "pair")))))))))))))))
  
(* normal_list<<(!Fst (!Partition (!Geq !Two) (!Range !Four)))>> = [1; 2]; *)
(* Quicksort *)
let _Quicksort =
  Expression.parse
    (Apply ((Expression.unparse _Fix),
       (Lambda ("q",
          (Apply
             ((Lambda ("sort",
                 (Lambda ("l",
                    (Apply ((Apply ((Var "l"), (Var "sort"))),
                       (Expression.unparse _Nil))))))),
             (Lambda ("a",
                (Lambda ("l",
                   (Apply
                      ((Lambda ("p",
                          (Apply
                             ((Apply ((Expression.unparse _Append),
                                 (Apply ((Var "q"),
                                    (Apply ((Expression.unparse _Fst),
                                       (Var "p"))))))),
                             (Apply
                                ((Apply ((Expression.unparse _Cons),
                                    (Var "a"))),
                                (Apply ((Var "q"),
                                   (Apply ((Expression.unparse _Snd),
                                      (Var "p"))))))))))),
                      (Apply
                         ((Apply ((Expression.unparse _Partition),
                             (Apply ((Expression.unparse _Geq), (Var "a"))))),
                         (Var "l")))))))))))))))
  
(* let _L=list[3;2;5;1] in normal_list<<(!Quicksort !L)>>
 = [1; 2; 3; 5]; -- (27s) *)
(* Note that quicksort has an exponential behaviour because of normal
   evaluation. Since all our computations terminate on data representations,
   we may use the applicative evaluation strategy. *)
(* applicative_list *)
let applicative_list t = eval_list_of_nats (vnf t)
  
(* let _L=list[3;2;5;1] in applicative_list<<(!Quicksort !L)>>
 = [1; 2; 3; 5]; -- (2s) *)
(* This one is much quicker; it is still exponential, though, because
the representation of data types is not adequate for simulating pattern
matching; for instance, pred is linear instead of being constant,
and (Geq m n) takes time m*n!2. There exist better representations of
data objects such as natural numbers, but they blow up to exponential size
if a proper sharing is not maintained. The de Bruijn representational 
scheme of terms is not directly suited to shared computations.

The ML computation strategy is close to the applicative strategy. However,
it is more lazy, in that it only computes the whnf of values of functional
types. Since e.g. integers are not represented as abstractions, there is no
direct analogue of ML's computation scheme in terms of pure lambda calculus. *)
(* Other representations *)
(* There are many possible representations for naturals. Here is one proposed
by Henk Barendregt. *)
(* Nat' *)
let _Zero' = _I
and _Succ' =
  Expression.parse
    (Lambda ("n",
       (Apply
          ((Apply ((Expression.unparse _Pair), (Expression.unparse _False))),
          (Var "n")))))
  
(* Barendregt *)
let rec barendregt n =
  if n = 0
  then _I
  else
    (let pair _L1 _L2 =
       nf
         (Expression.parse
            (Apply
               ((Apply ((Expression.unparse _Pair), (Expression.unparse _L1))),
               (Expression.unparse _L2))))
     in pair _False (barendregt (n - 1)))
  
let _Null' =
  Expression.parse
    (Lambda ("n", (Apply ((Var "n"), (Expression.unparse _True)))))
  
(* Remark that predecessor is now easy to compute: *)
let _Pred' =
  Expression.parse
    (Lambda ("n",
       (Apply
          ((Apply ((Apply ((Var "n"), (Expression.unparse _True))),
              (Expression.unparse _Zero'))),
          (Apply ((Var "n"), (Expression.unparse _False)))))))
  
(* let _One'= <<(!Succ' !Zero')>> in nf<<(!Pred' !One')>> = _Zero'; *)
(* Exercise. Program addition and multiplication with Barendregt's naturals. *)
(* We finish with a proposal of Michel Parigot *)
(* Parigot's naturals *)
let _Zero'' = Expression.parse (Lambda ("s", (Lambda ("z", (Var "z")))))
and _Succ'' =
  Expression.parse
    (Lambda ("n",
       (Lambda ("x",
          (Lambda ("s", (Apply ((Apply ((Var "s"), (Var "n"))), (Var "x")))))))))
  

