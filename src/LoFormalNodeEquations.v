From Coq Require Import List ZArith Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts.
Module LoFormalNodeEquations.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module L := LoFirrtl.

Lemma choose_action_permutation todo known chosen rest :
  C.choose_action todo known = Some (chosen,rest) ->
  Permutation todo (chosen::rest).
Proof.
  elim: todo chosen rest => [|head tail IH] chosen rest /=; first discriminate.
  case Ready: (C.action_ready head known).
  - move=> [= <- <-]. reflexivity.
  - case Pick: (C.choose_action tail known) => [[next remaining]|] //.
    move=> [= <- <-].
    eapply Permutation_trans.
    + apply perm_skip. exact (IH _ _ Pick).
    + apply perm_swap.
Qed.

Section Histories.
Variables (choices : F.invalid_choices) (phase : F.formal_phase) (path : C.path)
  (modules : seq C.modul) (memories : L.mapmem) (reads : Store.t)
  (child : R.child_evaluator).

(* Instrument the real successful worklist execution. This is derived from
   R.settle, not assumed as an independent execution or a checker certificate. *)
Inductive settlement_history : seq C.stmt -> seq VarOrder.T -> Store.t -> TE.env ->
  C.circuit_state -> seq C.stmt -> Store.t -> TE.env -> seq VarOrder.T ->
  C.circuit_state -> Prop :=
| HistoryDone known store types children :
    settlement_history [::] known store types children [::] store types known children
| HistoryStep todo known store types children chosen rest next_store next_types
    newly_known next_children executed final_store final_types final_known final_children :
    C.choose_action todo known = Some (chosen,rest) ->
    R.settle_action choices phase path modules memories reads child chosen store types children =
      Some (next_store,next_types,newly_known,next_children) ->
    settlement_history rest (newly_known ++ known) next_store next_types next_children
      executed final_store final_types final_known final_children ->
    settlement_history todo known store types children (chosen::executed)
      final_store final_types final_known final_children.

Lemma successful_settle_history fuel :
  forall todo known store types children final_store final_types final_known final_children,
  R.settle choices phase path modules memories reads child fuel todo known store types children =
    Some (final_store,final_types,final_known,final_children) ->
  exists executed, settlement_history todo known store types children executed
    final_store final_types final_known final_children.
Proof.
  elim: fuel => [|fuel IH] todo known store types children final_store final_types
    final_known final_children.
  - case: todo => [|head tail] /=; last discriminate.
    move=> Run. inversion Run; subst. exists [::]. constructor.
  - case Todo: todo => [|head tail].
    + cbn [R.settle]. move=> Run. inversion Run; subst. exists [::]. constructor.
    + rewrite E.settle_nonempty.
      case Pick: (C.choose_action (head::tail) known) => [[chosen rest]|] //.
      case Step: (R.settle_action choices phase path modules memories reads child chosen store types children)
        => [[[[next_store next_types] newly_known] next_children]|] //.
      move=> Run.
      have [executed History] := IH _ _ _ _ _ _ _ _ _ Run.
      exists (chosen::executed). econstructor; eassumption.
Qed.

Lemma history_consumes_all todo known store types children executed final_store final_types
  final_known final_children :
  settlement_history todo known store types children executed final_store final_types
    final_known final_children -> Permutation todo executed.
Proof.
  intro History. induction History.
  - reflexivity.
  - eapply Permutation_trans.
    + eapply choose_action_permutation. exact H.
    + apply perm_skip. exact IHHistory.
Qed.

Lemma history_executed_action todo known store types children executed final_store final_types
  final_known final_children target :
  settlement_history todo known store types children executed final_store final_types
    final_known final_children ->
  List.In target executed ->
  exists before_store before_types before_children after_store after_types produced after_children,
  R.settle_action choices phase path modules memories reads child target
    before_store before_types before_children =
    Some (after_store,after_types,produced,after_children).
Proof.
  move=> History. induction History.
  - contradiction.
  - move=> [Equal|Member].
    + subst target. do 7 eexists. exact H0.
    + exact (IHHistory Member).
Qed.

Lemma successful_settle_executes_member fuel todo known store types children final_store
  final_types final_known final_children target :
  R.settle choices phase path modules memories reads child fuel todo known store types children =
    Some (final_store,final_types,final_known,final_children) ->
  List.In target todo ->
  exists before_store before_types before_children after_store after_types produced after_children,
  R.settle_action choices phase path modules memories reads child target
    before_store before_types before_children =
    Some (after_store,after_types,produced,after_children).
Proof.
  move=> Run Member.
  have [executed History] := successful_settle_history fuel _ _ _ _ _ _ _ _ _ Run.
  have Order : Permutation todo executed.
  { eapply history_consumes_all. exact History. }
  eapply history_executed_action; [exact History|].
  eapply Permutation_in; eassumption.
Qed.
End Histories.

Lemma choose_action_ready todo known chosen rest :
  C.choose_action todo known = Some (chosen,rest) ->
  C.action_ready chosen known = true.
Proof.
  elim: todo chosen rest => [|head tail IH] chosen rest /=; first discriminate.
  case Ready: (C.action_ready head known).
  - move=> Run. inversion Run; subst. exact Ready.
  - case Pick: (C.choose_action tail known) => [[next remaining]|] //.
    move=> Run. inversion Run; subst. exact (IH _ _ Pick).
Qed.

Lemma settle_action_produced_targets choices phase path modules memories reads child action
  store types children final_store final_types produced final_children :
  R.settle_action choices phase path modules memories reads child action store types children =
    Some (final_store,final_types,produced,final_children) ->
  List.incl produced (E.action_targets action).
Proof.
  destruct action; cbn [R.settle_action]; try discriminate.
  all: intro Run.
  all: repeat match type of Run with
  | context [match ?test with _ => _ end] =>
    let Branch := fresh "Branch" in destruct test eqn:Branch; try discriminate
  end.
  all: inversion Run; subst; cbn [E.action_targets C.read_ids]; try apply List.incl_refl.
  move=> identifier Member.
  apply List.in_map_iff in Member as [port [Equal Member]].
  apply List.in_map_iff. exists port. split; [exact Equal|].
  apply List.filter_In in Member. exact (proj1 Member).
Qed.

Lemma history_store_frame choices phase path modules memories reads child todo known store types
  children executed final_store final_types final_known final_children identifier :
  settlement_history choices phase path modules memories reads child todo known store types
    children executed final_store final_types final_known final_children ->
  all (E.outside_targets identifier) todo ->
  Store.acc identifier final_store = Store.acc identifier store.
Proof.
  move=> History. induction History.
  - reflexivity.
  - move=> Outside.
    have [Chosen Remaining] : E.outside_targets identifier chosen /\
      all (E.outside_targets identifier) rest.
    { eapply E.choose_action_all; eassumption. }
    rewrite (IHHistory Remaining). eapply E.settle_action_frame; eassumption.
Qed.

Lemma history_type_frame choices phase path modules memories reads child todo known store types
  children executed final_store final_types final_known final_children identifier :
  settlement_history choices phase path modules memories reads child todo known store types
    children executed final_store final_types final_known final_children ->
  all (E.outside_targets identifier) todo ->
  TE.find identifier final_types = TE.find identifier types.
Proof.
  move=> History. induction History.
  - reflexivity.
  - move=> Outside.
    have [Chosen Remaining] : E.outside_targets identifier chosen /\
      all (E.outside_targets identifier) rest.
    { eapply E.choose_action_all; eassumption. }
    rewrite (IHHistory Remaining). eapply E.settle_action_type_frame; eassumption.
Qed.

Definition pending_targets (todo : seq C.stmt) := List.flat_map E.action_targets todo.
Definition targets_disjoint_known todo known : Prop :=
  forall identifier, List.In identifier (pending_targets todo) -> ~ List.In identifier known.

Lemma choose_action_targets_permutation todo known chosen rest :
  C.choose_action todo known = Some (chosen,rest) ->
  Permutation (pending_targets todo) (E.action_targets chosen ++ pending_targets rest).
Proof.
  move=> Pick. unfold pending_targets.
  change (Permutation (List.flat_map E.action_targets todo)
    (List.flat_map E.action_targets (chosen::rest))).
  apply Permutation_flat_map. eapply choose_action_permutation. exact Pick.
Qed.

Lemma nodup_app_disjoint (A : Type) (left right : seq A) :
  List.NoDup (left ++ right) ->
  forall identifier, List.In identifier left -> ~ List.In identifier right.
Proof.
  elim: left => [|head tail IH] /=; first contradiction.
  move=> Unique. inversion Unique as [|? ? Outside UniqueTail]; subst.
  move=> identifier [Equal|Member].
  - subst identifier. move=> Inside. apply Outside. apply List.in_or_app. by right.
  - exact (IH UniqueTail identifier Member).
Qed.

Lemma chosen_preserves_pending_invariant choices phase path modules memories reads child todo known
  store types children chosen rest next_store next_types produced next_children :
  C.choose_action todo known = Some (chosen,rest) ->
  R.settle_action choices phase path modules memories reads child chosen store types children =
    Some (next_store,next_types,produced,next_children) ->
  List.NoDup (pending_targets todo) -> targets_disjoint_known todo known ->
  List.NoDup (pending_targets rest) /\ targets_disjoint_known rest (produced ++ known) /\
  (forall identifier, List.In identifier (E.action_targets chosen) ->
    ~ List.In identifier (pending_targets rest)).
Proof.
  move=> Pick Step Unique Disjoint.
  have Order : Permutation (pending_targets todo)
    (E.action_targets chosen ++ pending_targets rest).
  { eapply choose_action_targets_permutation. exact Pick. }
  have Reordered : List.NoDup (E.action_targets chosen ++ pending_targets rest).
  { eapply Permutation_NoDup; eassumption. }
  have Separate : forall identifier, List.In identifier (E.action_targets chosen) ->
    ~ List.In identifier (pending_targets rest).
  { eapply nodup_app_disjoint. exact Reordered. }
  split.
  - eapply List.NoDup_app_remove_l. exact Reordered.
  - split; [|exact Separate].
    move=> identifier Remaining Member. apply List.in_app_or in Member as [New|Old].
    + have Chosen : List.In identifier (E.action_targets chosen).
      { eapply settle_action_produced_targets; eassumption. }
      exact (Separate identifier Chosen Remaining).
    + apply (Disjoint identifier); [|exact Old].
      eapply Permutation_in; [apply Permutation_sym; exact Order|].
      apply List.in_or_app. by right.
Qed.

(* Expression evaluation observes only its free references. Type agreement is
   explicit because primitive operation widths depend on reference types. *)
Definition agree_on {A : Type} (keys : seq VarOrder.T)
  (left right : VarOrder.T -> A) : Prop :=
  forall identifier, List.In identifier keys -> left identifier = right identifier.

Lemma agree_on_app A keys1 keys2 (left right : VarOrder.T -> A) :
  agree_on (keys1 ++ keys2) left right ->
  agree_on keys1 left right /\ agree_on keys2 left right.
Proof.
  move=> Agreement. split; move=> identifier Member; apply Agreement;
    apply List.in_or_app; [left|right]; exact Member.
Qed.

Lemma expression_type_locality (expression : fexpr VarOrder.T) :
  forall before after,
  agree_on (C.refs expression) (fun v => TE.vtyp v before) (fun v => TE.vtyp v after) ->
  L.type_of_fexpr expression before = L.type_of_fexpr expression after.
Proof.
  induction expression as [t word|op expression IH|op expression IH|
    op left IHleft right IHright|condition IHcondition left IHleft right IHright|
    condition IHcondition payload IHpayload|identifier];
    move=> before after Agreement; cbn in *.
  - reflexivity.
  - have Equal := IH before after Agreement. by destruct op; cbn; rewrite ?Equal.
  - have Equal := IH before after Agreement. by destruct op; cbn; rewrite ?Equal.
  - have [Left Right] := agree_on_app _ _ _ _ _ Agreement.
    have EqualLeft := IHleft before after Left.
    have EqualRight := IHright before after Right.
    by destruct op; cbn; rewrite ?EqualLeft ?EqualRight.
  - have [_ Tail] := agree_on_app _ _ _ _ _ Agreement.
    have [Left Right] := agree_on_app _ _ _ _ _ Tail.
    by rewrite (IHleft _ _ Left) (IHright _ _ Right).
  - have [_ Payload] := agree_on_app _ _ _ _ _ Agreement.
    exact (IHpayload before after Payload).
  - apply Agreement. by left.
Qed.

Lemma expression_value_locality (expression : fexpr VarOrder.T) :
  forall choices phase path root children before_store after_store before_types after_types,
  agree_on (C.refs expression) (fun v => Store.acc v before_store)
    (fun v => Store.acc v after_store) ->
  agree_on (C.refs expression) (fun v => TE.vtyp v before_types)
    (fun v => TE.vtyp v after_types) ->
  F.formal_value_at choices phase path root children expression before_store before_types =
  F.formal_value_at choices phase path root children expression after_store after_types.
Proof.
  induction expression as [t word|op expression IH|op expression IH|
    op left IHleft right IHright|condition IHcondition left IHleft right IHright|
    condition IHcondition payload IHpayload|identifier];
    move=> choices phase path root children before_store after_store before_types after_types
      Stores Types; cbn in *.
  - reflexivity.
  - by rewrite (IH _ _ _ _ _ _ _ _ _ Stores Types).
  - rewrite (IH _ _ _ _ _ _ _ _ _ Stores Types).
    by rewrite (expression_type_locality _ _ _ Types).
  - have [SL SR] := agree_on_app _ _ _ _ _ Stores.
    have [TL TR] := agree_on_app _ _ _ _ _ Types.
    rewrite (IHleft _ _ _ _ _ _ _ _ _ SL TL) (IHright _ _ _ _ _ _ _ _ _ SR TR).
    by rewrite (expression_type_locality _ _ _ TL) (expression_type_locality _ _ _ TR).
  - have [SC STail] := agree_on_app _ _ _ _ _ Stores.
    have [SL SR] := agree_on_app _ _ _ _ _ STail.
    have [TC TTail] := agree_on_app _ _ _ _ _ Types.
    have [TL TR] := agree_on_app _ _ _ _ _ TTail.
    rewrite (IHcondition _ _ _ _ _ _ _ _ _ SC TC)
      (IHleft _ _ _ _ _ _ _ _ _ SL TL) (IHright _ _ _ _ _ _ _ _ _ SR TR).
    by rewrite (expression_type_locality _ _ _ TL) (expression_type_locality _ _ _ TR).
  - have [SC SP] := agree_on_app _ _ _ _ _ Stores.
    have [TC TP] := agree_on_app _ _ _ _ _ Types.
    rewrite (IHcondition _ _ _ _ _ _ _ _ _ SC TC) (IHpayload _ _ _ _ _ _ _ _ _ SP TP).
    by rewrite (expression_type_locality _ _ _ TP).
  - have Equal : Store.acc identifier before_store = Store.acc identifier after_store.
    { apply Stores. by left. }
    by rewrite Equal.
Qed.

Lemma all_list_member (A : Type) (P : A -> bool) xs identifier :
  all P xs -> List.In identifier xs -> P identifier.
Proof.
  elim: xs => [|head tail IH] /=; first by [].
  move/andP => [Head Tail] [Equal|Member].
  - by subst identifier.
  - exact (IH Tail Member).
Qed.

Lemma mem_to_list_in (identifier : VarOrder.T) xs :
  identifier \in xs -> List.In identifier xs.
Proof.
  elim: xs => [|head tail IH] /=; first by [].
  rewrite in_cons. move/orP => [/eqP Equal|Member].
  - subst identifier. by left.
  - right. exact (IH Member).
Qed.

Lemma outside_targets_from_absent identifier todo :
  ~ List.In identifier (pending_targets todo) ->
  all (E.outside_targets identifier) todo.
Proof.
  elim: todo => [|head tail IH] //=.
  move=> Absent. apply/andP. split.
  - unfold E.outside_targets. apply/allP => target Member.
    apply/negP => /eqP Equal. subst target. apply Absent.
    unfold pending_targets. cbn. apply List.in_or_app. left.
    exact (mem_to_list_in _ _ Member).
  - apply IH. move=> Member. apply Absent.
    unfold pending_targets. cbn. apply List.in_or_app. by right.
Qed.

Definition final_node_equation choices phase path types store sink body : Prop :=
  TE.vtyp sink types = L.type_of_fexpr body types /\
  exists word,
    F.formal_value choices phase path (F.NodeBody sink) body store types = Some word /\
    Store.acc sink store = C.fit (L.type_of_fexpr body types) word.

Lemma history_final_node_equations choices phase path modules memories reads child todo known store
  types children executed final_store final_types final_known final_children :
  settlement_history choices phase path modules memories reads child todo known store types children
    executed final_store final_types final_known final_children ->
  List.NoDup (pending_targets todo) -> targets_disjoint_known todo known ->
  forall sink body, List.In (@Snode VarOrder.T sink body) todo ->
    final_node_equation choices phase path final_types final_store sink body.
Proof.
  move=> History. induction History.
  - contradiction.
  - move=> Unique Disjoint sink body Member.
    have [UniqueRest [DisjointRest Separate]] :
      List.NoDup (pending_targets rest) /\
      targets_disjoint_known rest (newly_known ++ known) /\
      (forall identifier, List.In identifier (E.action_targets chosen) ->
        ~ List.In identifier (pending_targets rest)).
    { eapply chosen_preserves_pending_invariant; eassumption. }
    have Order : Permutation todo (chosen::rest).
    { eapply choose_action_permutation. exact H. }
    have SelectedOrRest : List.In (@Snode VarOrder.T sink body) (chosen::rest).
    { eapply Permutation_in; eassumption. }
    destruct SelectedOrRest as [Selected|InRest].
    + subst chosen.
      have Ready : C.ready body known = true.
      { eapply choose_action_ready in H. exact H. }
      cbn [R.settle_action] in H0.
      case Value: (F.formal_value choices phase path (F.NodeBody sink) body store types)
        => [word|] in H0; last discriminate.
      inversion H0; subst next_store next_types newly_known next_children.
      have SinkAbsent : ~ List.In sink (pending_targets rest).
      { apply Separate. by left. }
      have SinkOutside := outside_targets_from_absent _ _ SinkAbsent.
      have SinkValue : Store.acc sink final_store = C.fit (L.type_of_fexpr body types) word.
      { rewrite (history_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History SinkOutside).
        apply Store.acc_upd_eq. exact: eqxx. }
      have SinkType : TE.vtyp sink final_types = L.type_of_fexpr body types.
      { unfold TE.vtyp.
        rewrite (history_type_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History SinkOutside).
        by rewrite (TE.Lemmas.find_add_eq (eqxx sink)). }
      have ReadStable identifier : List.In identifier (C.refs body) ->
        Store.acc identifier store = Store.acc identifier final_store /\
        TE.vtyp identifier types = TE.vtyp identifier final_types.
      { move=> Reference.
        have Known : List.In identifier known.
        { apply mem_to_list_in.
          exact (all_list_member VarOrder.T (fun v => v \in known)
            (C.refs body) identifier Ready Reference). }
        have Different : identifier != sink.
        { apply/negP => /eqP Equal. subst identifier.
          apply (Disjoint sink); [|exact Known].
          have TargetsOrder : Permutation (pending_targets todo)
            (E.action_targets (@Snode VarOrder.T sink body) ++ pending_targets rest).
          { eapply choose_action_targets_permutation. exact H. }
          eapply Permutation_in; [apply Permutation_sym; exact TargetsOrder|].
          apply List.in_or_app. left. by left. }
        have Outside : all (E.outside_targets identifier) rest.
        { apply outside_targets_from_absent. move=> Remaining.
          apply (DisjointRest identifier Remaining). apply List.in_or_app. by right. }
        split; symmetry.
        - rewrite (history_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
          exact (Store.acc_upd_neq Different).
        - unfold TE.vtyp.
          rewrite (history_type_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
          have Find : TE.find identifier (TE.add sink (L.type_of_fexpr body types) types) =
            TE.find identifier types.
          { apply TE.Lemmas.find_add_neq. by move/negP: Different. }
          by rewrite Find. }
      have StoreAgreement : agree_on (C.refs body)
        (fun v => Store.acc v store) (fun v => Store.acc v final_store).
      { move=> identifier Reference. exact (proj1 (ReadStable identifier Reference)). }
      have TypeAgreement : agree_on (C.refs body)
        (fun v => TE.vtyp v types) (fun v => TE.vtyp v final_types).
      { move=> identifier Reference. exact (proj2 (ReadStable identifier Reference)). }
      have BodyType := expression_type_locality body _ _ TypeAgreement.
      have BodyValue := expression_value_locality body choices phase path (F.NodeBody sink)
        [::] store final_store types final_types StoreAgreement TypeAgreement.
      split; [by rewrite -BodyType|]. exists word. split.
      * unfold F.formal_value in *. by rewrite -BodyValue Value.
      * by rewrite -BodyType.
    + exact (IHHistory UniqueRest DisjointRest sink body InRest).
Qed.

Corollary successful_settle_node_equations choices phase path modules memories reads child fuel
  todo known store types children final_store final_types final_known final_children :
  R.settle choices phase path modules memories reads child fuel todo known store types children =
    Some (final_store,final_types,final_known,final_children) ->
  List.NoDup (pending_targets todo) -> targets_disjoint_known todo known ->
  forall sink body, List.In (@Snode VarOrder.T sink body) todo ->
    final_node_equation choices phase path final_types final_store sink body.
Proof.
  move=> Run Unique Disjoint sink body Member.
  have [executed History] : exists executed,
    settlement_history choices phase path modules memories reads child todo known store types
      children executed final_store final_types final_known final_children.
  { eapply successful_settle_history. exact Run. }
  eapply history_final_node_equations; eassumption.
Qed.

Lemma list_in_to_mem (identifier : VarOrder.T) xs :
  List.In identifier xs -> identifier \in xs.
Proof.
  elim: xs => [|head tail IH] /=; first contradiction.
  move=> [Equal|Member].
  - subst identifier. by rewrite in_cons eqxx.
  - rewrite in_cons. apply/orP. right. exact (IH Member).
Qed.

Lemma uniq_implies_NoDup (identifiers : seq VarOrder.T) :
  uniq identifiers -> List.NoDup identifiers.
Proof.
  elim: identifiers => [|head tail IH] /=.
  - move=> _. constructor.
  - move/andP => [Outside Unique]. constructor; [|exact (IH Unique)].
    move=> Member. move/negP: Outside. apply. exact (list_in_to_mem _ _ Member).
Qed.

Lemma boolean_targets_disjoint_known todo known :
  all (fun identifier => identifier \notin known) (pending_targets todo) ->
  targets_disjoint_known todo known.
Proof.
  move=> Check identifier Target Member.
  have Outside : identifier \notin known.
  { exact (all_list_member VarOrder.T (fun v => v \notin known)
      (pending_targets todo) identifier Check Target). }
  move/negP: Outside. apply. exact (list_in_to_mem _ _ Member).
Qed.

Print Assumptions choose_action_permutation.
Print Assumptions successful_settle_history.
Print Assumptions successful_settle_executes_member.
Print Assumptions expression_type_locality.
Print Assumptions expression_value_locality.
Print Assumptions history_final_node_equations.
Print Assumptions successful_settle_node_equations.
Print Assumptions uniq_implies_NoDup.
Print Assumptions boolean_targets_disjoint_known.
End LoFormalNodeEquations.
