From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Types SsrOrder Var.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Import LoCircuit.LoCircuit.
Local Open Scope N_scope.
Local Notation "'Finput'" := (@Finput VarOrder.T).
Local Notation "'Foutput'" := (@Foutput VarOrder.T).
Local Notation "'FInmod'" := (@FInmod VarOrder.T).
Local Notation "'Fcircuit'" := (@Fcircuit VarOrder.T).
Local Notation "'Sfcnct'" := (@Sfcnct VarOrder.T).
Local Notation "'Smem'" := (@Smem VarOrder.T).
Local Notation "'Econst'" := (@Econst VarOrder.T).

(* A single reader and writer always address the same location. Both ports
   are enabled; the write takes effect at the edge after the observation. *)
Definition byte n := from_nat 8 n.
Definition eref (v : VarOrder.T) := @Eref VarOrder.T v.
Definition collision_ports : seq port :=
  [:: Finput 0 Fclock; Finput 1 (Fuint 8); Foutput 3 (Fuint 8)].
Definition collision_memory latency behavior :=
  @mk_fmem VarOrder.T 10 (Fuint 8) 2
    [:: @mk_freader_port VarOrder.T 11 12 13 14]
    [:: @mk_fwriter_port VarOrder.T 15 16 17 18 19]
    latency 1 behavior.
Definition collision_stmts latency behavior : seq stmt := [::
  Smem (collision_memory latency behavior);
  Sfcnct 11 (Econst (Fuint 1) [::false]);
  Sfcnct 13 (Econst (Fuint 1) [::true]); Sfcnct 14 (eref 0);
  Sfcnct 15 (Econst (Fuint 1) [::false]); Sfcnct 16 (eref 1);
  Sfcnct 17 (Econst (Fuint 1) [::true]); Sfcnct 18 (eref 0);
  Sfcnct 19 (Econst (Fuint 1) [::true]); Sfcnct 3 (eref 12)].
Definition collision_circuit latency behavior : circuit :=
  Fcircuit 50 [:: FInmod 50 collision_ports (collision_stmts latency behavior)].
Definition one_input : seq (VarOrder.T * seq bits) :=
  [:: (0, [:: [::true]]); (1, [::byte 7])].
Definition two_inputs : seq (VarOrder.T * seq bits) :=
  [:: (0, [:: [::true]; [::true]]); (1, [::byte 7; byte 9])].
Definition snapshot c inputs :=
  match run_circuit c inputs with
  | Some result =>
      match state_at [::] (final_state result) with
      | Some state => Some
          (to_nat (Store.acc 3 (current_values state)),
           to_nat (get_memory 10 (current_memories state) [::false]),
           to_nat (get_memory 10 (next_memories state) [::false]),
           cycles_executed result)
      | None => None end
  | None => None end.

Example async_undefined_is_supported :
  supported (Smem (collision_memory 0 undefined)) = true.
Proof. reflexivity. Qed.

Example async_undefined_reads_pre_edge_memory :
  snapshot (collision_circuit 0 undefined) one_input =
    Some (0%nat, 0%nat, 7%nat, 1%nat).
Proof. vm_compute. reflexivity. Qed.

Example async_undefined_reads_committed_value_next_cycle :
  snapshot (collision_circuit 0 undefined) two_inputs =
    Some (7%nat, 7%nat, 9%nat, 2%nat).
Proof. vm_compute. reflexivity. Qed.

Example existing_old_mode_still_runs :
  snapshot (collision_circuit 0 old) two_inputs =
    Some (7%nat, 7%nat, 9%nat, 2%nat).
Proof. vm_compute. reflexivity. Qed.

Example sync_undefined_still_rejected :
  run_circuit (collision_circuit 1 undefined) one_input = None.
Proof. vm_compute. reflexivity. Qed.

Example async_new_still_rejected :
  run_circuit (collision_circuit 0 new) one_input = None.
Proof. vm_compute. reflexivity. Qed.

Example sync_new_still_rejected :
  run_circuit (collision_circuit 1 new) one_input = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions async_undefined_reads_pre_edge_memory.
Print Assumptions async_undefined_reads_committed_value_next_cycle.
Print Assumptions existing_old_mode_still_runs.
Print Assumptions sync_undefined_still_rejected.
