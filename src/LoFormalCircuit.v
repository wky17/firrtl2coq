From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Types SsrOrder Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
Set Implicit Arguments.
Unset Strict Implicit.
Module LoFormalCircuit.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module L := LoFirrtl.
Import C.
(* Each cycle has stable structurally named choices. Initialization is Initial;
   external input sample k is Cycle k, independently of trace length. *)
Fixpoint initialize_regs (choices : F.invalid_choices) phase path ss initial te s rs
  : option (Store.t * Store.t) :=
  match ss with
  | [::] => Some (s,rs)
  | Sreg r :: tl =>
    let reset_value e :=
      match F.formal_value choices phase path (F.RegisterResetValue (rid r)) e s te with
      | Some word => Some (fit (type r) word) | None => None end in
    let ov := match initial with
    | Some previous =>
      let held := Store.acc (rid r) (next_registers previous) in
      match initialization_reset r with
      | NRst => Some held
      | Rst cond e =>
        if ready cond (map fst (TE.elements te)) && ready e (map fst (TE.elements te)) then
          match L.type_of_fexpr cond te with
          | Fuint 1 => Some held
          | Fasyncreset =>
            match F.formal_value choices phase path
              (F.RegisterResetCondition (rid r)) cond s te with
            | Some vc => if is_zero vc then Some held else reset_value e
            | None => None end
          | _ => None end
        else None end
    | None => match initialization_reset r with
      | NRst => Some (zeros_of (type r))
      | Rst cond e =>
        if ready e (map fst (TE.elements te)) && ready cond (map fst (TE.elements te)) &&
          match L.type_of_fexpr cond te with Fuint 1 | Fasyncreset => true | _ => false end
        then reset_value e else None end end in
    match ov with
    | Some v => initialize_regs choices phase path tl initial te
      (Store.upd (rid r) v s) (Store.upd (rid r) v rs)
    | None => None end
  | _ :: tl => initialize_regs choices phase path tl initial te s rs end.

Fixpoint register_drives (choices : F.invalid_choices) phase path (ss : seq stmt)
  (regs ks : seq VarOrder.T) s te rs : option Store.t :=
  match ss with
  | [::] => Some rs
  | Sfcnct v e :: tl => if v \in regs then
      if ready e ks then
        match F.formal_value choices phase path (F.ConnectionBody v) e s te with
        | Some word => register_drives choices phase path tl regs ks s te (Store.upd v word rs)
        | None => None end
      else None
    else register_drives choices phase path tl regs ks s te rs
  | Sinvalid v :: tl => if v \in regs then
      match TE.find v te with
      | Some t => match F.choose_value choices phase path (F.SinkSite v) t with
        | Some word => register_drives choices phase path tl regs ks s te (Store.upd v word rs)
        | None => None end
      | None => None end
    else register_drives choices phase path tl regs ks s te rs
  | _ :: tl => register_drives choices phase path tl regs ks s te rs end.

Lemma invalid_register_drive choices phase path v tl regs ks s te rs t word :
  v \in regs -> TE.find v te = Some t ->
  F.choose_value choices phase path (F.SinkSite v) t = Some word ->
  register_drives choices phase path (@Sinvalid VarOrder.T v :: tl) regs ks s te rs =
  register_drives choices phase path tl regs ks s te (Store.upd v word rs).
Proof. by move=> Member Typ Choice /=; rewrite Member Typ Choice. Qed.

Fixpoint reset_and_fit (choices : F.invalid_choices) phase path ss ks s te rs
  : option Store.t :=
  match ss with
  | [::] => Some rs
  | Sreg r :: tl => if Store.acc (clock r) s != [::true] then None else
    let ov := match reset r with
    | NRst => Some (Store.acc (rid r) rs)
    | Rst cond e => if ready cond ks && ready e ks then
        match F.formal_value choices phase path (F.RegisterResetCondition (rid r)) cond s te with
        | Some vc => if is_zero vc then Some (Store.acc (rid r) rs)
          else F.formal_value choices phase path (F.RegisterResetValue (rid r)) e s te
        | None => None end
      else None end in
    match ov with
    | Some word => reset_and_fit choices phase path tl ks s te
      (Store.upd (rid r) (fit (type r) word) rs)
    | None => None end
  | _ :: tl => reset_and_fit choices phase path tl ks s te rs end.

(* The child evaluator is a parameter, so the combinational worklist can be
   studied independently of hierarchical recursion. It receives the same module,
   instance path and input sample as the original local settle closure. *)
Definition settlement_result := (Store.t * TE.env * seq VarOrder.T * circuit_state)%type.
Definition child_evaluator := VarOrder.T -> path -> sample -> option circuit_state.
Definition settle_action (choices : F.invalid_choices) phase p ms mm rd
  (child_runner : child_evaluator) (st : stmt) s tenv children
  : option settlement_result :=
  match st with
              | Snode v e => let t := L.type_of_fexpr e tenv in
                  match F.formal_value choices phase p (F.NodeBody v) e s tenv with
                  | Some word => Some (Store.upd v (fit t word) s, TE.add v t tenv, [::v],children)
                  | None => None end
              | Sfcnct v e => match TE.find v tenv with
                  | Some t => match F.formal_value choices phase p (F.ConnectionBody v) e s tenv with
                    | Some word => Some (Store.upd v (fit t word) s,tenv,[::v],children)
                    | None => None end
                  | None => None end
              | Sinvalid v => match TE.find v tenv with
                  | Some t => match F.choose_value choices phase p (F.SinkSite v) t with
                    | Some word => Some (Store.upd v word s,tenv,[::v],children)
                    | None => None end
                  | None => None end
              | Smem m => match load_reads (reader m) m (get_memory (mid m) mm) rd s with
                  | Some s' => Some (s',tenv,read_ids m,children) | None => None end
              | Sinst i => match find_module (imid i) ms with
                  | Some (FInmod _ cps _) => match bind_ports cps (iports i) s with
                    | Some ci => match child_runner (imid i) (p ++ [::iid i]) ci with
                      | Some states => match state_at (p ++ [::iid i]) states with
                        | Some child => Some (copy_outputs cps (iports i) (current_values child) s,tenv,
                            map port_id (filter (fun q => ~~ is_input q) (iports i)), states ++ children)
                        | None => None end
                      | None => None end
                    | None => None end
                  | _ => None end
              | _ => None end.

Fixpoint settle (choices : F.invalid_choices) phase p ms mm rd child_runner
  (n : nat) (todo : seq stmt) (ks : seq VarOrder.T)
  (s : Store.t) (tenv : TE.env) (children : circuit_state)
  : option settlement_result :=
  match todo with
  | [::] => Some (s,tenv,ks,children)
  | _ => match n with
    | 0 => None
    | S n' => match choose_action todo ks with
      | None => None
      | Some (st,rest) =>
        match settle_action choices phase p ms mm rd child_runner st s tenv children with
        | Some (s',te',known,cs) =>
          settle choices phase p ms mm rd child_runner n' rest (known ++ ks) s' te' cs
        | None => None end
      end
    end
  end.

Fixpoint eval_module (choices : F.invalid_choices) phase (fuel : nat) (ms : seq modul) (mi : VarOrder.T)
  (p : path) (previous : circuit_state) (inputs : sample) (resetting : bool)
  : option circuit_state :=
  match fuel with
  | 0 => None
  | S fuel' => match find_module mi ms with
    | Some (FInmod _ ps ss) =>
      if all (fun p => explicit (port_type p)) ps && all supported ss &&
         uniq (map port_id ps ++ flatten (map declared ss)) &&
         uniq (flatten (map drivers ss)) && valid_sample ps inputs then
      let previous_module := if resetting then None else state_at p previous in
      let input_te := L.upd_typenv_fports (filter is_input ps) (TE.empty _) in
      let te := type_env ps ss in
      match initialize_regs choices phase p ss previous_module input_te (input_store inputs) Store.empty with
      | None => None
      | Some (s0, rs0) =>
        let mm := match previous_module with Some prev => next_memories prev | None => initial_memories ss end in
        let rd := match previous_module with Some prev => next_reads prev | None => Store.empty end in
        let work := pending ss in
        match settle choices phase p ms mm rd
          (fun child child_path child_inputs =>
            eval_module choices phase fuel' ms child child_path previous child_inputs resetting)
          (size work) work (map fst inputs ++ reg_ids ss) s0 te [::] with
        | Some (s,tenv,ks,children) =>
          if all_known (map port_id (filter (fun q => ~~ is_input q) ps)) ks then
          if resetting then Some ((p, ModuleState s mm rs0 mm rd)::children) else
          match register_drives choices phase p ss (reg_ids ss) ks s tenv rs0,
                edge_memories ss ks s mm rd with
          | Some raw_regs, Some (mm',rd') => match reset_and_fit choices phase p ss ks s tenv raw_regs with
              | Some regs => Some ((p,ModuleState s mm regs mm' rd')::children)
              | None => None end
          | _, _ => None end else None
        | None => None end
      end else None
    | _ => None end
  end.

Fixpoint execute_samples (choices : F.invalid_choices) index ms top inputs state
  : option circuit_state :=
  match inputs with
  | [::] => Some state
  | sample::tl => match eval_module choices (F.Cycle index) (size ms) ms top
      [::] state sample false with
    | Some next => execute_samples choices (S index) ms top tl next
    | None => None end end.
Definition input_count (inputs : seq (VarOrder.T * seq bits)) :=
  match inputs with [::] => 0%nat | (_,samples)::_ => size samples end.
Definition observation_phase (inputs : seq (VarOrder.T * seq bits)) :=
  match input_count inputs with O => F.Initial | S k => F.Cycle k end.
Definition run_circuit (choices : F.invalid_choices) (c : circuit)
  (input_sequences : seq (VarOrder.T * seq bits)) : option execution :=
  let '(Fcircuit top ms) := c in
  match find_module top ms with
  | Some (FInmod _ ps _) =>
    let ins := filter is_input ps in
    let n := input_count input_sequences in
    if uniq (map module_id ms) && uniq (map fst input_sequences) &&
       (size input_sequences == size ins) &&
       all (fun p => match lookup (port_id p) input_sequences with
         Some xs => size xs == n | None => false end) ins then
    let samples := map (fun k => map (fun vx => (vx.1, nth [::] vx.2 k)) input_sequences) (iota 0 n) in
    if all (valid_sample ps) samples then
    let reset_inputs := head (zero_sample ps) samples in
    match eval_module choices F.Initial (size ms) ms top [::] [::] reset_inputs true with
    | Some initial => match execute_samples choices 0 ms top samples initial with
      | Some final => Some (Execution final n) | None => None end
    | None => None end else None else None
  | _ => None end.

(* Prefix composition increments the cycle index by precisely the number of
   consumed samples; choices do not restart when extending a history. *)
Lemma execute_samples_append choices prefix suffix :
  forall index ms top state,
  execute_samples choices index ms top (prefix ++ suffix) state =
  match execute_samples choices index ms top prefix state with
  | Some middle => execute_samples choices (index + size prefix) ms top suffix middle
  | None => None end.
Proof.
  elim: prefix => [|sample prefix IH] index ms top state /=.
  - by rewrite addn0.
  - case: (eval_module choices (F.Cycle index) (size ms) ms top [::] state sample false)
      => [middle|] //.
    rewrite IH. by rewrite addnS addSn.
Qed.
End LoFormalCircuit.
