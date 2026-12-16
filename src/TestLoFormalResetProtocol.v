From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalResetProtocol.

Module TestLoFormalResetProtocol.
Module P := LoFormalResetProtocol.LoFormalResetProtocol.
Module C := LoCircuit.LoCircuit.

(* A data port precedes the reset port. The input count is determined by
   the data stream and the reset stream must be located by identifier. *)
Definition top p : C.circuit :=
  @Fcircuit VarOrder.T (0%num)
    [:: @FInmod VarOrder.T (0%num)
          [:: @Finput VarOrder.T (1%num) (Fuint 2); p] [::]].
Definition dut t := top (@Finput VarOrder.T (2%num) t).
Definition words (xs : seq bits) : seq (VarOrder.T * seq bits) :=
  [:: (1%num, nseq (size xs) [:: true; false]); (2%num, xs)].
Definition startup := P.StartupReset (2%num).
Definition high : bits := [:: true].
Definition low : bits := [:: false].
Definition cycles policy t xs :=
  match P.run_circuit policy (fun _ _ _ _ => [::]) (dut t) (words xs) with
  | Some r => Some (C.cycles_executed r)
  | None => None
  end.

Example empty_has_no_cycle : cycles startup (Fuint 1) [::] = Some 0%nat.
Proof. by vm_compute. Qed.
Example high_at_actual_cycle_zero :
  cycles startup (Fuint 1) [:: high] = Some 1%nat.
Proof. by vm_compute. Qed.
Example async_high_then_low :
  cycles startup Fasyncreset [:: high; low; low] = Some 3%nat.
Proof. by vm_compute. Qed.
Example low_start_rejected : cycles startup (Fuint 1) [:: low] = None.
Proof. by vm_compute. Qed.
Example second_pulse_rejected :
  cycles startup (Fuint 1) [:: high; low; high] = None.
Proof. by vm_compute. Qed.
Example second_pulse_unrestricted :
  cycles P.Unrestricted (Fuint 1) [:: high; low; high] = Some 3%nat.
Proof. by vm_compute. Qed.
Example wrong_width_rejected :
  P.check startup (dut (Fuint 2)) (words [:: high]) = false.
Proof. by vm_compute. Qed.
Example output_rejected :
  P.check startup (top (@Foutput VarOrder.T (2%num) (Fuint 1))) (words [:: high]) = false.
Proof. by vm_compute. Qed.
Example missing_stream_rejected :
  P.check startup (dut (Fuint 1)) [::] = false.
Proof. by vm_compute. Qed.
Example short_stream_rejected :
  P.check startup (dut (Fuint 1))
    [:: (1%num, [:: [:: true; false]]); (2%num, [::])] = false.
Proof. by vm_compute. Qed.
Example malformed_reset_word_rejected :
  P.check startup (dut (Fuint 1)) (words [:: [:: true; false]]) = false.
Proof. by vm_compute. Qed.
End TestLoFormalResetProtocol.
