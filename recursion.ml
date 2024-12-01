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
  
(* Rice theorem in lambda calculus *)
(* First some preliminaries on Godel numberings *)
(* Cantor : encoding of pairing as a bijection N*N~N *)
let cantor (n, m) = m + (((n + m) * ((n + m) + 1)) / 2)
  
(* proj(cantor p)=p (p:N*N) and cantor(proj(n)=n (n:N) *)
let proj p =
  let rec dec (sum, sigma) =
    (* sum=n+m, sigma=0+1+...+n, where p=cantor(n,m)=sigma+m *)
    let m = p - sigma
    in
      if sum >= m
      then ((sum - m), m)
      else dec ((sum + 1), ((sigma + sum) + 1))
  in dec (0, 0)
  
(* Godel numbering of term as an injection into positive integers *)
let rec godel =
  function
  | Ref n -> (2 * n) + 1
  | Abs t -> 2 * (cantor (0, (godel t)))
  | App (t, u) -> 2 * (cantor ((godel t), (godel u)))
  
(* ungodel (godel t) = t *)
let rec ungodel g =
  if g <= 0
  then error "Godel numbers are positive"
  else
    if odd g
    then Ref ((g - 1) / 2)
    else
      (let (m, n) = proj (g / 2)
       in if m = 0 then Abs (ungodel n) else App ((ungodel m), (ungodel n)))
  
(* godel _Delta = 88 && godel _Omega = 31328 && _Omega = ungodel 31328; *)
(* Godel numbers become large very quickly - we need exact arithmetic *)
(* godel _Fix = 6941718342796165477078794502929179108365127687513804648; *)
(* Kleene brackets [|t|] compose Church with Godel *)
let kleene t = church (godel t)
  

