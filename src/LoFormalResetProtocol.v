From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.

Module LoFormalResetProtocol.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.

Inductive reset_policy :=
| Unrestricted
| StartupReset (reset_id : VarOrder.T).

Definition top_reset_input (c : C.circuit) (id : VarOrder.T) : bool :=
  let '(Fcircuit top ms) := c in
  match C.find_module top ms with
  | Some (FInmod _ ps _) =>
      has (fun p : C.port =>
        match p with
        | Finput v (Fuint 1) | Finput v Fasyncreset => id == v
        | _ => false
        end) ps
  | _ => false
  end.

(* An empty trace has no Cycle 0. Initial is still the original
   initialization evaluation and consumes no sample. The check never writes
   a port, inserts a cycle, or changes the phase used for symbolic choices. *)
Definition reset_words (count : nat) : seq bits :=
  match count with
  | O => [::]
  | S n => [:: true] :: nseq n [:: false]
  end.

Definition startup_trace (id : VarOrder.T)
    (inputs : seq (VarOrder.T * seq bits)) : bool :=
  match C.lookup id inputs with
  | Some xs => xs == reset_words (R.input_count inputs)
  | None => false
  end.

Definition check (policy : reset_policy) (c : C.circuit) inputs : bool :=
  match policy with
  | Unrestricted => true
  | StartupReset id => top_reset_input c id && startup_trace id inputs
  end.

Definition run_circuit policy (choices : F.invalid_choices) c inputs :=
  if check policy c inputs then R.run_circuit choices c inputs else None.

Lemma unrestricted_run choices c inputs :
  run_circuit Unrestricted choices c inputs = R.run_circuit choices c inputs.
Proof. by []. Qed.

Lemma run_circuit_original policy choices c inputs result :
  run_circuit policy choices c inputs = Some result ->
  R.run_circuit choices c inputs = Some result.
Proof. by rewrite /run_circuit; case: (check policy c inputs). Qed.

Lemma startup_reset_trace id choices c inputs result :
  run_circuit (StartupReset id) choices c inputs = Some result ->
  top_reset_input c id /\
  C.lookup id inputs = Some (reset_words (R.input_count inputs)).
Proof.
  rewrite /run_circuit /check.
  case E: (top_reset_input c id && startup_trace id inputs) => // _.
  move/andP: E => [Hport Htrace]; split; first exact Hport.
  move: Htrace; rewrite /startup_trace.
  case: (C.lookup id inputs) => [xs|] //.
  by move/eqP => ->.
Qed.

(* This is exactly the sample map used by LoFormalCircuit.run_circuit. *)
Definition cycle_sample (inputs : seq (VarOrder.T * seq bits)) k : C.sample :=
  map (fun vx => (vx.1, nth [::] vx.2 k)) inputs.

Lemma lookup_cycle_sample id inputs k xs :
  C.lookup id inputs = Some xs ->
  C.lookup id (cycle_sample inputs k) = Some (nth [::] xs k).
Proof.
  rewrite /cycle_sample.
  elim: inputs => [|[v vs] tl IH] //=.
  case: (id == v); last exact IH.
  by move=> [->].
Qed.

Lemma reset_words_size n : size (reset_words n) = n.
Proof. by case: n => [|n] //=; rewrite size_nseq. Qed.

Lemma reset_words_nth n k :
  k < n -> nth [::] (reset_words n) k = [:: k == 0].
Proof.
  case: n => [|n]; first by rewrite ltn0.
  case: k => [|k] //=.
  by rewrite ltnS => Bound; rewrite nth_nseq Bound.
Qed.

Theorem startup_reset_samples id choices c inputs result :
  run_circuit (StartupReset id) choices c inputs = Some result ->
  exists xs, C.lookup id inputs = Some xs /\
    size xs = R.input_count inputs /\
    forall k, k < size xs -> nth [::] xs k = [:: k == 0].
Proof.
  move=> H.
  move: (startup_reset_trace id choices c inputs result H) => [_ Trace].
  exists (reset_words (R.input_count inputs)).
  by rewrite Trace reset_words_size; split => //; split => //; apply: reset_words_nth.
Qed.

Theorem startup_reset_cycle_sample id choices c inputs result :
  run_circuit (StartupReset id) choices c inputs = Some result ->
  forall k, k < R.input_count inputs ->
    C.lookup id (cycle_sample inputs k) = Some [:: k == 0].
Proof.
  move=> H k Bound.
  move: (startup_reset_trace id choices c inputs result H) => [_ Trace].
  by rewrite (lookup_cycle_sample id inputs k _ Trace) (reset_words_nth _ k Bound).
Qed.
End LoFormalResetProtocol.
