(* Standalone regression. Optional argv[1] retains generated Coq plus a kernel
   test of the exact list order/IDs, ready for coqc with the library mappings. *)
let read path =
 let ic = open_in path in
 let text = really_input_string ic (in_channel_length ic) in close_in ic; text
let contains s sub =
 let rec find i = i + String.length sub <= String.length s &&
   (String.sub s i (String.length sub) = sub || find (i+1)) in find 0
let () =
 let ports = 261 and nodes = 531 in
 let input = Filename.temp_file "lo-large-model" ".fir" in
 let retain = Array.length Sys.argv = 2 in
 let output = if retain then Sys.argv.(1) else Filename.temp_file "lo-large-model" ".v" in
 Fun.protect ~finally:(fun () -> Sys.remove input; if not retain then Sys.remove output) (fun () ->
  let oc = open_out input in
  output_string oc "FIRRTL version 1.2.0\ncircuit Large :\n  module Large :\n";
  for i = 0 to ports-1 do Printf.fprintf oc "    input p%d : UInt<1>\n" i done;
  for i = 0 to nodes-1 do Printf.fprintf oc "    node n%d = UInt<1>(0)\n" i done;
  close_out oc;
  let ast = Hifirrtl_lang.Parser.hiparse input in
  let oc = open_out output in
  let identifiers = Coqgen_lo.emit_file_with_identifiers oc ast in close_out oc;
  let expect_id name expected =
    let actual = List.find_opt (fun (_,key) -> key=name) identifiers in
    if actual <> Some (expected,name) then failwith ("changed ID allocation for "^name) in
  expect_id "module:Large" 0;
  expect_id "Large:n0" nodes;
  expect_id ("Large:n" ^ string_of_int (nodes-1)) 1;
  expect_id "Large:p0" (nodes+1);
  expect_id ("Large:p" ^ string_of_int (ports-1)) (nodes+ports);
  if List.map fst identifiers <> List.init (nodes+ports+1) (fun n -> n) then
    failwith "identifier sidecar is not contiguous and sorted";
  let text = read output in
  if contains text "N.of_nat" then failwith "IDs still elaborate through unary nat";
  List.iter (fun marker -> if not (contains text marker) then failwith ("missing "^marker))
   ["lo_module_0_ports_chunk_2"; "lo_module_0_stmts_chunk_4";
    "(lo_module_0_stmts_chunk_0 ++ lo_module_0_stmts_chunk_1)";
    "lo_module_0_stmt_530"];
  List.iter (fun line -> if String.length line > 5000 then failwith "unbounded list literal")
   (String.split_on_char '\n' text);
  let oc = open_out_gen [Open_wronly; Open_append] 0o644 output in
  output_string oc "\n(* Generated regression obligations: inspect the actual emitted AST. *)\n";
  Printf.fprintf oc "Example generated_statement_sequence_exact : lo_module_0_stmts = %s.\nProof. reflexivity. Qed.\n"
    (Coqgen_lo.seq (List.init nodes (fun n -> "lo_module_0_stmt_" ^ string_of_int n)));
  Printf.fprintf oc "Example generated_port_sequence_exact : lo_module_0_ports = %s.\nProof. reflexivity. Qed.\n"
    (Coqgen_lo.seq (List.init ports (fun n -> "lo_module_0_port_" ^ string_of_int n)));
  Printf.fprintf oc "Example generated_statement_order :\n  map (fun st : fstmt VarOrder.T => match st with @Snode _ v _ => v | _ => (0%%num : VarOrder.T) end) lo_module_0_stmts =\n  map N.of_nat (rev (iota 1 %d)).\nProof. vm_compute. reflexivity. Qed.\n" nodes;
  Printf.fprintf oc "Example generated_port_order :\n  map (fun p : fport VarOrder.T => match p with @Finput _ v _ | @Foutput _ v _ => v end) lo_module_0_ports =\n  map N.of_nat (iota %d %d).\nProof. vm_compute. reflexivity. Qed.\n" (nodes+1) ports;
  output_string oc "Example binary_id_matches_previous_nat_conversion : (65536%num) = N.of_nat 65536.\nProof. vm_compute. reflexivity. Qed.\n";
  close_out oc;
  Printf.printf "PASS: %d ordered nodes and %d ports emit bounded chunks, balanced appends and binary IDs.\n" nodes ports)
