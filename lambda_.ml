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

(* The following grammar allows ML expressions and patterns for
   pure lambda expressions (concrete syntax)
   and closed pure lambda terms (abstract syntax with de Bruijn indexes) *)
