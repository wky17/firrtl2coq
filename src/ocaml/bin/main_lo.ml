let () =
 let formal = Array.exists ((=) "--formal") Sys.argv in
 let args = Array.of_list (List.filter ((<>) "--formal") (Array.to_list Sys.argv)) in
 if Array.length args <> 3 && Array.length args <> 4 then
   (prerr_endline "Usage: main_lo [--formal] INPUT OUTPUT [IDMAP.tsv]"; exit 2);
 let ast = try Hifirrtl_lang.Parser.hiparse args.(1) with e -> prerr_endline ("PARSE: "^Printexc.to_string e); exit 3 in
 try let oc=open_out args.(2) in
   let ids = Coqgen_lo.emit_file_with_identifiers ~formal oc ast in close_out oc;
   if Array.length args = 4 then begin
     let map = open_out args.(3) in
     List.iter (fun (identifier,name) -> Printf.fprintf map "%d\t%s\n" identifier name) ids;
     close_out map
   end
 with e -> prerr_endline ("CONVERT: "^Printexc.to_string e); exit 4
