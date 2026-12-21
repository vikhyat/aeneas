(** A fresh trace per translation. Sequential mode gives a stable order
    without synchronizing the interpreter on each observation. *)
let directory = ref ""
let rows = ref 0
let channel = lazy (
  let path = Filename.concat !directory "transfers" in
  let ch = open_out_gen [Open_wronly; Open_creat; Open_excl; Open_text] 0o600 path in
  at_exit (fun () -> close_out ch);
  ch)

let emit line =
  if !directory <> "" then (
    let out = Lazy.force channel in
    incr rows;
    output_string out line;
    output_char out '\n')

let finish () =
  if !directory <> "" then (
    let out = Lazy.force channel in
    Printf.fprintf out "end %d\n" !rows;
    flush out)
