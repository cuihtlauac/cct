type ('tok, 'a) t = 'tok Seq.t -> ('a * 'tok Seq.t) option

val success : 'a -> ('tok, 'a) t

val failure : ('tok, 'a) t

val bind : ('tok, 'a) t -> ('a -> ('tok, 'b) t) -> ('tok, 'b) t

val contrabind : ('tok_a, 'c) t -> ('tok_b -> 'tok_a Seq.t) -> ('tok_b, 'c) t

val contrabind' : ('tok_a, 'c) t -> ('tok_b -> ('tok_a, 'c) t) -> ('tok_b, 'c) t

val app : ('tok, 'a -> 'b) t -> ('tok, 'a) t -> ('tok, 'b) t

val map : ('a -> 'b) -> ('tok, 'a) t -> ('tok, 'b) t

val contramap : ('tok_b -> 'tok_a) -> ('tok_a, 'c) t -> ('tok_b, 'c) t

val or_else : ('tok, 'a) t -> ('tok, 'a) t -> ('tok, 'a) t

val kleene : ('tok, 'a) t -> ('tok, 'a Seq.t) t

val ignore_left : ('tok, 'a) t -> ('tok, 'a) t -> ('tok, 'a) t
val ignore_right : ('tok, 'a) t -> ('tok, 'a) t -> ('tok, 'a) t

module Char : sig

  type nonrec 'a t = (char, 'a) t

  val single : char -> char t

  val digit : char t

  val minuscule : char t

  val majuscule : char t

  val letter : char t

  val alphanum : char t

  val whitespace : char t

  val punctuation : char t

  val bracket : char t

  val quote : char t

  val misc : char t

  val math : char t

  val symbol : char t

end

val separator : (char, unit) t

val nat : (char, int) t

val word : (char, string) t

val wrap_par : (char, 'a) t -> (char, 'a) t
