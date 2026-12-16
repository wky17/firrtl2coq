let () =
 let usage = "Usage: main_lo [--formal] [--startup-reset TOP_PORT] INPUT OUTPUT [IDMAP.tsv]" in
 let rec options formal startup_reset positional = function
 | [] -> formal,startup_reset,List.rev positional
 | "--formal"::tl -> options true startup_reset positional tl
 | "--startup-reset"::name::tl ->
   if startup_reset <> None || String.length name = 0 || name.[0] = '-' then
     invalid_arg "invalid or repeated --startup-reset";
   options formal (Some name) positional tl
 | flag::_ when String.length flag > 0 && flag.[0] = '-' -> invalid_arg ("unknown or incomplete option: " ^ flag)
 | arg::tl -> options formal startup_reset (arg::positional) tl in
 try
   let formal,startup_reset,positional = options false None [] (List.tl (Array.to_list Sys.argv)) in
   if List.length positional <> 2 && List.length positional <> 3 then invalid_arg usage;
   if startup_reset <> None && not formal then invalid_arg "--startup-reset requires --formal";
   let args = Array.of_list positional in
   let ast = Hifirrtl_lang.Parser.hiparse args.(0) in
   let oc = open_out args.(1) in
   let ids = Fun.protect ~finally:(fun () -> close_out_noerr oc)
     (fun () -> Coqgen_lo.emit_file_with_identifiers ~formal ?startup_reset oc ast) in
   if Array.length args = 3 then begin
     let map = open_out args.(2) in
     Fun.protect ~finally:(fun () -> close_out_noerr map) (fun () ->
       List.iter (fun (identifier,name) -> Printf.fprintf map "%d\t%s\n" identifier name) ids)
   end
 with e -> prerr_endline ("CONVERT: " ^ Printexc.to_string e); exit 4
