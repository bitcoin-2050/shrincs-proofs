(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Runs the Rocq specification on test vectors, as tests/vectors/CheckVectors.lean runs the Lean one: each line holds a
   label, what the reference implementation of BIP 363 answered, a message, a context, a public key and a signature. *)

(* The bytes a field writes in hexadecimal, a dash when there is none. *)
let bytes_of_field field =
  if field = "-" then []
  else if String.length field mod 2 <> 0 then failwith "an odd number of digits"
  else List.init (String.length field / 2) (fun place -> int_of_string ("0x" ^ String.sub field (2 * place) 2))

(* A verdict means accepted when it is `1` or `accepted`; anything else names the reason of a refusal. *)
let is_accepted verdict = verdict = "1" || verdict = "accepted"

(* The label of a line, and whether the specification answers as the reference did. *)
let check_line line =
  match String.split_on_char ' ' line with
  | [label; verdict; message; context; public_key; signature] ->
    let answer =
      Specification.shrincs_verify (bytes_of_field message) (bytes_of_field signature) (bytes_of_field context)
        (bytes_of_field public_key)
    in
    (label, answer = is_accepted verdict)
  | fields -> failwith (Printf.sprintf "%d fields, not 6" (List.length fields))

let lines_of file = In_channel.with_open_text file In_channel.input_all |> String.split_on_char '\n'

let () =
  let is_vector line = line <> "" && line.[0] <> '#' in
  let files = List.tl (Array.to_list Sys.argv) in
  let answers = List.concat_map (fun file -> List.map check_line (List.filter is_vector (lines_of file))) files in
  let different = List.filter (fun (_, is_same) -> not is_same) answers in
  List.iter (fun (label, _) -> prerr_endline (label ^ ": the specification does not answer as the reference")) different;
  Printf.printf "%d vectors, %d different\n" (List.length answers) (List.length different);
  exit (if different = [] && answers <> [] then 0 else 1)
