From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.
Module LoFormalExecutionFacts.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.

Lemma choose_action_all (P : C.stmt -> bool) todo known chosen rest :
  all P todo -> C.choose_action todo known = Some (chosen,rest) ->
  P chosen /\ all P rest.
Proof.
  elim: todo chosen rest => [|head tail IH] chosen rest /=; first discriminate.
  move/andP => [Head Tail].
  case Ready: (C.action_ready head known).
  - by move=> [= <- <-]; split.
  - case Pick: (C.choose_action tail known) => [[next remaining]|] //.
    move=> [= <- <-].
    have [Chosen Remaining] := IH _ _ Tail Pick.
    split; [exact Chosen|]. by rewrite /= Head Remaining.
Qed.

Lemma settle_nonempty choices phase path ms mm reads child fuel head tail known store types children :
  R.settle choices phase path ms mm reads child fuel.+1 (head::tail) known store types children =
  match C.choose_action (head::tail) known with
  | Some (chosen,rest) =>
    match R.settle_action choices phase path ms mm reads child chosen store types children with
    | Some (next_store,next_types,newly_known,next_children) =>
      R.settle choices phase path ms mm reads child fuel rest (newly_known ++ known)
        next_store next_types next_children
    | None => None end
  | None => None end.
Proof. reflexivity. Qed.

Lemma settle_known_monotone choices phase path ms mm reads child fuel :
  forall todo known store types children final_store final_types final_known final_children,
  R.settle choices phase path ms mm reads child fuel todo known store types children =
    Some (final_store,final_types,final_known,final_children) ->
  forall identifier : VarOrder.T, identifier \in known -> identifier \in final_known.
Proof.
  elim: fuel => [|fuel IH] todo known store types children final_store final_types
    final_known final_children.
  - case: todo => [|head tail] /=; last discriminate.
    move=> Run. inversion Run; subst. by move=> identifier Member.
  - case Todo: todo => [|head tail].
    + cbn [R.settle]. move=> Run. inversion Run; subst. by move=> identifier Member.
    + rewrite settle_nonempty.
      case Pick: (C.choose_action (head::tail) known) => [[chosen rest]|] //.
      case Step: (R.settle_action choices phase path ms mm reads child chosen store types children)
        => [[[[next_store next_types] newly_known] next_children]|] //.
      move=> Run identifier Member.
      eapply IH; [exact Run|].
      by rewrite mem_cat Member orbT.
Qed.

(* A conservative syntactic footprint. Instance input ports are included too;
   this makes the frame independent of assumptions about port correspondence. *)
Definition action_targets (st : C.stmt) : seq VarOrder.T :=
  match st with
  | Snode v _ | Sfcnct v _ | Sinvalid v => [::v]
  | Smem memory => map (@data VarOrder.T) (reader memory)
  | Sinst instance => map C.port_id (iports instance)
  | _ => [::] end.
Definition outside_targets identifier st :=
  all (fun target => identifier != target) (action_targets st).

Lemma copy_outputs_frame ports instance_ports child identifier :
  forall store,
  all (fun target => identifier != target) (map C.port_id instance_ports) ->
  Store.acc identifier (C.copy_outputs ports instance_ports child store) =
    Store.acc identifier store.
Proof.
  elim: ports instance_ports => [|port ports IH] instance_ports store;
    case: instance_ports => [|instance_port instance_ports] //=.
  move/andP => [Head Tail].
  case: (C.is_input port).
  - exact (IH _ _ Tail).
  - rewrite (IH _ _ Tail). exact (Store.acc_upd_neq Head).
Qed.

Lemma load_reads_frame ports memory oldmem oldreads identifier :
  forall store final_store,
  C.load_reads ports memory oldmem oldreads store = Some final_store ->
  all (fun target => identifier != target) (map (@data VarOrder.T) ports) ->
  Store.acc identifier final_store = Store.acc identifier store.
Proof.
  elim: ports => [|port ports IH] store final_store /=.
  - by move=> [= <-].
  - move=> Run /andP [Head Tail].
    repeat match type of Run with
    | context [if ?test then _ else _] =>
      let Branch := fresh "Branch" in destruct test eqn:Branch; try discriminate
    end.
    all: rewrite (IH _ _ Run Tail); exact (Store.acc_upd_neq Head).
Qed.

Lemma settle_action_frame choices phase path ms mm reads child st store types children
  final_store final_types newly_known final_children identifier :
  R.settle_action choices phase path ms mm reads child st store types children =
    Some (final_store,final_types,newly_known,final_children) ->
  outside_targets identifier st ->
  Store.acc identifier final_store = Store.acc identifier store.
Proof.
  destruct st; cbn [R.settle_action]; try discriminate.
  all: intro Run; unfold outside_targets, action_targets; cbn.
  all: repeat match type of Run with
  | context [match ?test with _ => _ end] =>
    let Branch := fresh "Branch" in destruct test eqn:Branch; try discriminate
  end.
  all: inversion Run; subst; intro Outside.
  - eapply load_reads_frame; eassumption.
  - apply copy_outputs_frame. exact Outside.
  - apply Store.acc_upd_neq. by move/andP: Outside => [Different _].
  - apply Store.acc_upd_neq. by move/andP: Outside => [Different _].
  - apply Store.acc_upd_neq. by move/andP: Outside => [Different _].
Qed.

Lemma settle_action_type_frame choices phase path ms mm reads child st store types children
  final_store final_types newly_known final_children identifier :
  R.settle_action choices phase path ms mm reads child st store types children =
    Some (final_store,final_types,newly_known,final_children) ->
  outside_targets identifier st ->
  TE.find identifier final_types = TE.find identifier types.
Proof.
  destruct st; cbn [R.settle_action]; try discriminate.
  all: intro Run; unfold outside_targets, action_targets; cbn.
  all: repeat match type of Run with
  | context [match ?test with _ => _ end] =>
    let Branch := fresh "Branch" in destruct test eqn:Branch; try discriminate
  end.
  all: inversion Run; subst; intro Outside; try reflexivity.
  apply TE.Lemmas.find_add_neq. by move/andP: Outside => [/negP Different _].
Qed.

Lemma settle_store_frame choices phase path ms mm reads child fuel :
  forall todo known store types children final_store final_types final_known final_children identifier,
  R.settle choices phase path ms mm reads child fuel todo known store types children =
    Some (final_store,final_types,final_known,final_children) ->
  all (outside_targets identifier) todo ->
  Store.acc identifier final_store = Store.acc identifier store.
Proof.
  elim: fuel => [|fuel IH] todo known store types children final_store final_types
    final_known final_children identifier.
  - case: todo => [|head tail] /=; last discriminate.
    by move=> Run; inversion Run; subst.
  - case Todo: todo => [|head tail].
    + cbn [R.settle]. by move=> Run; inversion Run; subst.
    + rewrite settle_nonempty.
      case Pick: (C.choose_action (head::tail) known) => [[chosen rest]|] //.
      case Step: (R.settle_action choices phase path ms mm reads child chosen store types children)
        => [[[[next_store next_types] newly_known] next_children]|] //.
      move=> Run Outside.
      have [Chosen Remaining] : outside_targets identifier chosen /\
        all (outside_targets identifier) rest.
      { eapply choose_action_all; eassumption. }
      rewrite (IH _ _ _ _ _ _ _ _ _ _ Run Remaining).
      eapply settle_action_frame; eassumption.
Qed.

Lemma settle_type_frame choices phase path ms mm reads child fuel :
  forall todo known store types children final_store final_types final_known final_children identifier,
  R.settle choices phase path ms mm reads child fuel todo known store types children =
    Some (final_store,final_types,final_known,final_children) ->
  all (outside_targets identifier) todo ->
  TE.find identifier final_types = TE.find identifier types.
Proof.
  elim: fuel => [|fuel IH] todo known store types children final_store final_types
    final_known final_children identifier.
  - case: todo => [|head tail] /=; last discriminate.
    by move=> Run; inversion Run; subst.
  - case Todo: todo => [|head tail].
    + cbn [R.settle]. by move=> Run; inversion Run; subst.
    + rewrite settle_nonempty.
      case Pick: (C.choose_action (head::tail) known) => [[chosen rest]|] //.
      case Step: (R.settle_action choices phase path ms mm reads child chosen store types children)
        => [[[[next_store next_types] newly_known] next_children]|] //.
      move=> Run Outside.
      have [Chosen Remaining] : outside_targets identifier chosen /\
        all (outside_targets identifier) rest.
      { eapply choose_action_all; eassumption. }
      rewrite (IH _ _ _ _ _ _ _ _ _ _ Run Remaining).
      eapply settle_action_type_frame; eassumption.
Qed.

Lemma eval_module_root_exists choices phase fuel ms mi path previous inputs resetting states :
  R.eval_module choices phase fuel ms mi path previous inputs resetting = Some states ->
  exists state, C.state_at path states = Some state.
Proof.
  destruct fuel as [|fuel]; [discriminate|].
  cbn [R.eval_module].
  intro Run.
  repeat match type of Run with
  | context [match ?x with _ => _ end] =>
      let Branch := fresh "Branch" in destruct x eqn:Branch; cbn in Run; try discriminate
  end.
  all: inversion Run; subst; eexists; cbn; rewrite eqseqE eqxx; reflexivity.
Qed.

Lemma execute_samples_root_exists choices samples :
  forall index ms top initial states,
  R.execute_samples choices index ms top samples initial = Some states ->
  (exists state, C.state_at [::] initial = Some state) ->
  exists state, C.state_at [::] states = Some state.
Proof.
  elim: samples => [|sample samples IH] index ms top initial states /=.
  - by move=> [<-].
  - case Step: (R.eval_module choices (F.Cycle index) (size ms) ms top
      [::] initial sample false) => [middle|] //.
    move=> Tail _.
    eapply IH; [exact Tail|].
    eapply eval_module_root_exists; exact Step.
Qed.

Lemma run_circuit_summary choices circuit inputs result :
  R.run_circuit choices circuit inputs = Some result ->
  C.cycles_executed result = R.input_count inputs /\
  exists state, C.state_at [::] (C.final_state result) = Some state.
Proof.
  destruct circuit as [top ms]. unfold R.run_circuit.
  intro Run.
  repeat match type of Run with
  | context [match ?x with _ => _ end] =>
      let Branch := fresh "Branch" in destruct x eqn:Branch; cbn in Run; try discriminate
  end.
  inversion Run; subst. split; [reflexivity|].
  eapply execute_samples_root_exists; [eassumption|].
  eapply eval_module_root_exists; eassumption.
Qed.

Corollary run_circuit_root_exists choices circuit inputs result :
  R.run_circuit choices circuit inputs = Some result ->
  exists state, C.state_at [::] (C.final_state result) = Some state.
Proof. by move/run_circuit_summary => [_ Root]. Qed.

Corollary run_circuit_cycle_count choices circuit inputs result :
  R.run_circuit choices circuit inputs = Some result ->
  C.cycles_executed result = R.input_count inputs.
Proof. by move/run_circuit_summary => [Count _]. Qed.

Lemma input_count_prefix identifier samples rest j :
  R.input_count (map (fun kv => (kv.1,take j kv.2))
    ((identifier,samples)::rest)) = minn j (size samples).
Proof. by rewrite /R.input_count /= size_take. Qed.

Lemma nonempty_prefix_observation_phase identifier samples rest j :
  (0 < j)%nat -> (j <= size samples)%nat ->
  R.observation_phase (map (fun kv => (kv.1,take j kv.2))
    ((identifier,samples)::rest)) = F.Cycle j.-1.
Proof.
  move=> Positive Within.
  rewrite /R.observation_phase input_count_prefix (minn_idPl Within).
  clear Within. by case: j Positive => [|j].
Qed.

Lemma run_circuit_nonempty_final_phase choices circuit inputs result :
  R.run_circuit choices circuit inputs = Some result ->
  (0 < R.input_count inputs)%nat ->
  exists index, C.cycles_executed result = index.+1 /\
    R.observation_phase inputs = F.Cycle index.
Proof.
  move/run_circuit_cycle_count => Count.
  case Size: (R.input_count inputs) => [|index] // _.
  exists index. split; [by rewrite Count Size|].
  by rewrite /R.observation_phase Size.
Qed.

Print Assumptions settle_known_monotone.
Print Assumptions settle_store_frame.
Print Assumptions settle_type_frame.
Print Assumptions run_circuit_summary.
Print Assumptions nonempty_prefix_observation_phase.
Print Assumptions run_circuit_nonempty_final_phase.
End LoFormalExecutionFacts.
