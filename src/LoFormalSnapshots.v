From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
Module LoFormalSnapshots.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module L := LoFirrtl.

(* A direct decomposition of the existing evaluator. Its data witnesses and
   equations are conclusions of successful execution, never extra run inputs. *)
Definition settlement_snapshot choices phase fuel modules module_id path previous inputs resetting
  (state : C.module_state) : Prop :=
  exists ports statements initial_store initial_regs final_types final_known children,
  C.find_module module_id modules = Some (@FInmod VarOrder.T module_id ports statements) /\
  R.initialize_regs choices phase path statements
    (if resetting then None else C.state_at path previous)
    (L.upd_typenv_fports (filter C.is_input ports) (TE.empty _))
    (C.input_store inputs) Store.empty = Some (initial_store,initial_regs) /\
  R.settle choices phase path modules
    (match if resetting then None else C.state_at path previous with
      | Some prev => C.next_memories prev | None => C.initial_memories statements end)
    (match if resetting then None else C.state_at path previous with
      | Some prev => C.next_reads prev | None => Store.empty end)
    (fun child child_path child_inputs =>
      R.eval_module choices phase fuel.-1 modules child child_path previous child_inputs resetting)
    (size (C.pending statements)) (C.pending statements)
    (map fst inputs ++ C.reg_ids statements) initial_store (C.type_env ports statements) [::] =
    Some (C.current_values state,final_types,final_known,children).

Lemma find_module_actual_identifier identifier modules actual ports statements :
  C.find_module identifier modules = Some (@FInmod VarOrder.T actual ports statements) ->
  actual = identifier.
Proof.
  elim: modules => [|head tail IH] /=; first discriminate.
  case Equal: (C.module_id head == identifier).
  - move=> Lookup. inversion Lookup; subst head.
    move/eqP: Equal. by cbn [C.module_id].
  - exact IH.
Qed.

Lemma eval_module_settlement_snapshot choices phase fuel modules module_id path previous inputs
  resetting states :
  R.eval_module choices phase fuel modules module_id path previous inputs resetting = Some states ->
  exists state, C.state_at path states = Some state /\
    settlement_snapshot choices phase fuel modules module_id path previous inputs resetting state.
Proof.
  destruct fuel as [|fuel]; [discriminate|]. cbn [R.eval_module].
  intro Run.
  repeat match type of Run with
  | context [match ?test with _ => _ end] =>
    let Branch := fresh "Branch" in destruct test eqn:Branch; cbn in Run; try discriminate
  end.
  all: inversion Run; subst.
  all: match goal with
  | Lookup : C.find_module ?identifier ?modules = Some (@FInmod _ ?actual ?ports ?statements) |- _ =>
      let Equal := fresh "Identifier" in
      have Equal : actual = identifier by (eapply find_module_actual_identifier; exact Lookup);
      rewrite Equal in Lookup; clear Equal
  end.
  all: eexists; split; [cbn; rewrite eqseqE eqxx; reflexivity|].
  all: unfold settlement_snapshot; cbn [predn].
  all: do 7 eexists; repeat split; try eassumption.
  all: repeat match goal with
  | Lookup : C.state_at ?path ?previous = ?value |- context [C.state_at ?path ?previous] =>
      rewrite Lookup
  end.
  all: cbn [C.current_values]; try eassumption.
all: rewrite Branch Identifier; reflexivity.
Qed.

Lemma eval_module_node_equations choices phase fuel modules module_id path previous inputs resetting
  states ports statements :
  C.find_module module_id modules = Some (@FInmod VarOrder.T module_id ports statements) ->
  R.eval_module choices phase fuel modules module_id path previous inputs resetting = Some states ->
  List.NoDup (N.pending_targets (C.pending statements)) ->
  N.targets_disjoint_known (C.pending statements) (map fst inputs ++ C.reg_ids statements) ->
  exists state final_types,
    C.state_at path states = Some state /\
    forall sink body, List.In (@Snode VarOrder.T sink body) (C.pending statements) ->
      N.final_node_equation choices phase path final_types (C.current_values state) sink body.
Proof.
  move=> Lookup Run Unique Disjoint.
  have [state [Root Snapshot]] : exists state,
    C.state_at path states = Some state /\
      settlement_snapshot choices phase fuel modules module_id path previous inputs resetting state.
  { eapply eval_module_settlement_snapshot. exact Run. }
  destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
    [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
  rewrite Lookup in Actual. inversion Actual; subst actual_ports actual_statements.
  exists state,final_types. split; [exact Root|].
  move=> sink body Member.
  eapply N.successful_settle_node_equations; eassumption.
Qed.

Print Assumptions eval_module_settlement_snapshot.
Print Assumptions eval_module_node_equations.
End LoFormalSnapshots.
