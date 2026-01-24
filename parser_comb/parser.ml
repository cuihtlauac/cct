type ('tok, 'a) t = 'tok Seq.t -> ('a * 'tok Seq.t) option

let success c tok_seq = Some (c, tok_seq)

let failure _ = None

let bind pa f tok_seq = Option.bind (pa tok_seq) (fun (x, pa) -> f x pa)

let ( let* ) = bind

let contrabind pa f tok_b_seq = Seq.(match tok_b_seq () with
  | Nil -> None
  | Cons (b, tok_b_seq) -> Option.map (fun (c, _) -> (c, tok_b_seq)) (b |> f |> pa))

let contrabind' (_pa : ('tok_a, 'c) t) (_f : 'tok_b -> ('tok_a, 'c) t) : ('tok_b, 'c) t =
  fun (tok_b_seq : 'tok_b Seq.t) -> Seq.(match tok_b_seq () with
  | Nil -> None
  | Cons (_b, _tok_b_seq) -> None
  )

let app pa_f pa_x =
  let* f = pa_f in
  let* x = pa_x in
  success (f x)

let ( <@> ) = app

let map f pa_x =
  let* x = pa_x in
  success (f x)

let contramap f (pa : ('tok_a, 'c) t) (s : 'b_tok Seq.t) =
  let rec loop n =
    let u, v = Seq.(take n s, drop n s) in
    Seq.(match u |> map f |> pa with
    | Some (c, _) -> Some (c, v)
    | None when (v () <> Nil) -> loop (n + 1)
    | _ -> None) in
  loop 0

let or_else pa_lft pa_rht tok_seq = match pa_lft tok_seq with
  | None -> pa_rht tok_seq
  | x -> x

let ( <|> ) = or_else

let rec kleene pa tok_seq =
  tok_seq |> Seq.(success cons <@> pa <@> kleene pa <|> success empty)

let ignore_left pa_lft pa_rht  = let* _ = pa_lft in pa_rht
let ignore_right pa_lft pa_rht = let* x = pa_rht in let* _ = pa_lft in success x

(* let ( *> ) = ignore_left *)

(* char tokens *)
module Char = struct

  type nonrec 'a t = (char, 'a) t

  let pred c = char_of_int (int_of_char c - 1)

  let range lo =
    let rec loop acc hi = if hi < lo then acc else loop (hi :: acc) (pred hi) in
    loop []

  let single c pa = match pa () with
    | Seq.Cons (x, pa) when x = c -> Some (x, pa)
    | _ -> None

  let group u = List.fold_left (fun p c -> single c <|> p) failure u

  let digit = range '0' '9' |> group

  let minuscule = range 'a' 'z' |> group

  let majuscule = range 'A' 'Z' |> group

  let letter = minuscule <|> majuscule

  let alphanum = digit <|> letter

  let whitespace = [ '\t'; '\n'; '\r'; ' ' ] |> group

  let punctuation = [ '!'; ','; '.'; ':'; ';'; '?' ] |> group

  let bracket = [ '('; ')'; '['; ']'; '{'; '}' ] |> group

  let quote = [ '"'; '\''; '`' ] |> group

  let misc = [ '#'; '$'; '%'; '&'; '@'; '\\'; '~' ] |> group

  let math = [ '*'; '+'; '-'; '/'; '<'; '='; '>'; '^'; '|' ] |> group

  let symbol = punctuation <|> bracket <|> quote <|> misc <|> math

end

let separator =
  let* _ = Char.whitespace in
  let* _ = kleene Char.whitespace in
  success ()

let nat =
  let int_digit = map (fun c -> int_of_char c - 48) Char.digit in
  let f n c = 10 * n + c in
  success (Seq.fold_left f) <@> int_digit <@> kleene int_digit

let word =
  let pa = Char.single '_' <|> Char.alphanum in
  let* c = pa in
  let* s = kleene pa in
  success (Seq.cons c s) |> map String.of_seq

let wrap_par pa =
  let* _ = Char.(let* _ = single '(' in whitespace) in
  let* x = pa in
  let* _ = Char.(let* _ = whitespace in single ')') in
  success x
(*
let lexer =
  let* u = kleene Char.(let* _ = kleene Char.whitespace in word <|> map (String.make 1) symbol) in
  let* _ = kleene Char.whitespace in
  success u
*)
