From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoVerification LoFormalExpr LoFormalCircuit.

(* Formal properties use exactly the choices, instance path and observation
   phase of the formal runner.  Legacy LoVerification remains unchanged. *)
Module LoFormalVerification.
Module C := LoCircuit.LoCircuit.
Module V := LoVerification.LoVerification.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Module L := LoFirrtl.

Definition expr_true (choices : F.invalid_choices) phase path root
  (ps : seq C.port) (ss : seq C.stmt) (e : fexpr VarOrder.T)
  (state : C.module_state) : Prop :=
  let te := V.complete_types (size ss) ss (C.type_env ps ss) in
  L.type_of_fexpr e te = Fuint 1 /\
  F.formal_value choices phase path root e (C.current_values state) te = Some [::true].

Definition local_property property_id choices phase path ps ss en predicate state : Prop :=
  expr_true choices phase path (F.PropertyEnable property_id) ps ss en state ->
  expr_true choices phase path (F.PropertyPredicate property_id) ps ss predicate state.

Definition all_instances (c : C.circuit) (mi : VarOrder.T) property_id
  choices phase (en predicate : fexpr VarOrder.T) (states : C.circuit_state) : Prop :=
  let '(Fcircuit top ms) := c in
  forall path, V.module_at ms top path = Some mi ->
    match C.find_module mi ms, C.state_at path states with
    | Some (FInmod _ ps ss), Some state =>
        local_property property_id choices phase path ps ss en predicate state
    | _, _ => False end.

Definition prefix_inputs (j : nat) (inputs : seq (VarOrder.T * seq bits)) :=
  map (fun kv => (fst kv, take j (snd kv))) inputs.

(* No failed prefix can satisfy legal-trace assumptions.  The same choices
   function is reused on every prefix; Initial and Cycle k are not shifted. *)
Definition assumptions_along (c : C.circuit) (choices : F.invalid_choices)
  (inputs : seq (VarOrder.T * seq bits))
  (holds : F.formal_phase -> C.circuit_state -> Prop) : Prop :=
  forall j : nat, 0 < j -> j <= R.input_count inputs ->
    let prefix := prefix_inputs j inputs in
    match R.run_circuit choices c prefix with
    | Some result => holds (R.observation_phase prefix) (C.final_state result)
    | None => False end.

Definition bit_constant (bit : bool) : fexpr VarOrder.T :=
  @Econst VarOrder.T (Fuint 1) [::bit].

Lemma true_constant_expr_true choices phase path root ps ss state :
  expr_true choices phase path root ps ss (bit_constant true) state.
Proof. split; reflexivity. Qed.

Lemma false_constant_not_expr_true choices phase path root ps ss state :
  ~ expr_true choices phase path root ps ss (bit_constant false) state.
Proof. intros [_ Value]. discriminate Value. Qed.

Lemma true_constant_local_property index choices phase path ps ss en state :
  local_property index choices phase path ps ss en (bit_constant true) state.
Proof. intros _. apply true_constant_expr_true. Qed.

Lemma false_enable_local_property index choices phase path ps ss predicate state :
  local_property index choices phase path ps ss (bit_constant false) predicate state.
Proof.
  intros Enable. exfalso.
  exact (false_constant_not_expr_true choices phase path
    (F.PropertyEnable index) ps ss state Enable).
Qed.

Lemma invalid_free_expr_true_iff_legacy choices phase path root ps ss e state :
  F.invalid_free e = true ->
  (expr_true choices phase path root ps ss e state <-> V.expr_true ps ss e state).
Proof.
  intros Free. unfold expr_true, V.expr_true.
  rewrite (F.invalid_free_value e choices phase path root (C.current_values state)
    (V.complete_types (size ss) ss (C.type_env ps ss)) Free).
  split; intros [Typ Value]; split; [exact Typ| |exact Typ|].
  - inversion Value. reflexivity.
  - rewrite Value. reflexivity.
Qed.

Lemma invalid_free_local_property_iff_legacy index choices phase path ps ss en predicate state :
  F.invalid_free en = true -> F.invalid_free predicate = true ->
  (local_property index choices phase path ps ss en predicate state <->
    V.local_property ps ss en predicate state).
Proof.
  intros FreeEn FreePredicate. unfold local_property, V.local_property.
  rewrite (invalid_free_expr_true_iff_legacy choices phase path
    (F.PropertyEnable index) ps ss en state FreeEn).
  rewrite (invalid_free_expr_true_iff_legacy choices phase path
    (F.PropertyPredicate index) ps ss predicate state FreePredicate).
  reflexivity.
Qed.

(* Without invalid_free, two occurrences of the same syntax can have independent
   choices under the enable and predicate roots; see the counterexample below. *)
Lemma invalid_free_reflexive_property index choices phase path ps ss e state :
  F.invalid_free e = true ->
  local_property index choices phase path ps ss e e state.
Proof.
  intros Free.
  apply (proj2 (invalid_free_local_property_iff_legacy index choices phase path
    ps ss e e state Free Free)).
  intros Holds. exact Holds.
Qed.

Lemma invalid_free_all_instances_iff_legacy c mi index choices phase en predicate states :
  F.invalid_free en = true -> F.invalid_free predicate = true ->
  (all_instances c mi index choices phase en predicate states <->
    V.all_instances c mi en predicate states).
Proof.
  intros FreeEn FreePredicate. destruct c as [top ms].
  split.
  - intros All path Path. specialize (All path Path).
    destruct (C.find_module mi ms) as [modul|];
      [destruct modul as [mid ps ss|mid ps ss]|];
      destruct (C.state_at path states) as [state|]; try exact All.
    apply (proj1 (invalid_free_local_property_iff_legacy index choices phase path
      ps ss en predicate state FreeEn FreePredicate)). exact All.
  - intros All path Path. specialize (All path Path).
    destruct (C.find_module mi ms) as [modul|];
      [destruct modul as [mid ps ss|mid ps ss]|];
      destruct (C.state_at path states) as [state|]; try exact All.
    apply (proj2 (invalid_free_local_property_iff_legacy index choices phase path
      ps ss en predicate state FreeEn FreePredicate)). exact All.
Qed.

Lemma all_instances_from_local c mi index choices phase en predicate states :
  (forall top ms path, c = @Fcircuit VarOrder.T top ms ->
    V.module_at ms top path = Some mi ->
    exists ps ss state,
      C.find_module mi ms = Some (@FInmod VarOrder.T mi ps ss) /\
      C.state_at path states = Some state /\
      local_property index choices phase path ps ss en predicate state) ->
  all_instances c mi index choices phase en predicate states.
Proof.
  destruct c as [top ms]. intros Local path Path.
  destruct (Local top ms path Logic.eq_refl Path)
    as [ps [ss [state [Mod [State Property]]]]].
  rewrite Mod State. exact Property.
Qed.

Lemma all_instances_at_root top ms index choices phase en predicate states ps ss state :
  all_instances (@Fcircuit VarOrder.T top ms) top index choices phase en predicate states ->
  C.find_module top ms = Some (@FInmod VarOrder.T top ps ss) ->
  C.state_at [::] states = Some state ->
  local_property index choices phase [::] ps ss en predicate state.
Proof.
  intros All Mod State. specialize (All [::] Logic.eq_refl).
  rewrite Mod State in All. exact All.
Qed.

Lemma missing_root_state_rejects_property top ms index choices phase en predicate states :
  C.state_at [::] states = None ->
  ~ all_instances (@Fcircuit VarOrder.T top ms) top index choices phase en predicate states.
Proof.
  intros Missing All. specialize (All [::] Logic.eq_refl).
  rewrite Missing in All. destruct (C.find_module top ms) as [modul|];
    [destruct modul|]; exact All.
Qed.

Lemma missing_module_rejects_property top ms index choices phase en predicate states :
  C.find_module top ms = None ->
  ~ all_instances (@Fcircuit VarOrder.T top ms) top index choices phase en predicate states.
Proof.
  intros Missing All. specialize (All [::] Logic.eq_refl).
  rewrite Missing in All. exact All.
Qed.

Lemma assumptions_along_prefix_success c choices inputs holds j :
  assumptions_along c choices inputs holds ->
  0 < j -> j <= R.input_count inputs ->
  exists result,
    R.run_circuit choices c (prefix_inputs j inputs) = Some result /\
    holds (R.observation_phase (prefix_inputs j inputs)) (C.final_state result).
Proof.
  intros Along Positive Bound. specialize (Along j Positive Bound).
  unfold assumptions_along in Along.
  destruct (R.run_circuit choices c (prefix_inputs j inputs)) as [result|] eqn:Run.
  - exists result. split; [reflexivity|exact Along].
  - contradiction.
Qed.

Lemma failed_prefix_rejects_assumptions c choices inputs holds j :
  0 < j -> j <= R.input_count inputs ->
  R.run_circuit choices c (prefix_inputs j inputs) = None ->
  ~ assumptions_along c choices inputs holds.
Proof.
  intros Positive Bound Run Along. specialize (Along j Positive Bound).
  unfold assumptions_along in Along.
  rewrite Run in Along. exact Along.
Qed.

Lemma assumptions_along_mono c choices inputs holds1 holds2 :
  (forall phase states, holds1 phase states -> holds2 phase states) ->
  assumptions_along c choices inputs holds1 ->
  assumptions_along c choices inputs holds2.
Proof.
  intros Imply Along j Positive Bound. specialize (Along j Positive Bound).
  unfold assumptions_along in Along.
  cbv zeta.
  destruct (R.run_circuit choices c (prefix_inputs j inputs)) as [result|]; [|exact Along].
  exact (Imply _ _ Along).
Qed.

Lemma empty_input_assumptions c choices holds :
  assumptions_along c choices [::] holds.
Proof.
  intros j Positive Bound. simpl in Bound. move: Bound. rewrite leqn0 => /eqP Equal.
  subst j. discriminate Positive.
Qed.

(* These are checks of the real formal-property definitions, not substitutes
   for any generated assertion or for existence of a NutShell execution. *)
Example no_empty_state_proof top ms index choices phase en predicate :
  ~ all_instances (@Fcircuit VarOrder.T top ms) top index choices phase en predicate [::].
Proof. apply missing_root_state_rejects_property. reflexivity. Qed.

Example no_failed_prefix_proof c choices inputs holds :
  0 < R.input_count inputs ->
  R.run_circuit choices c (prefix_inputs 1 inputs) = None ->
  ~ assumptions_along c choices inputs holds.
Proof.
  intros Nonempty Failed. apply (failed_prefix_rejects_assumptions c choices inputs holds 1).
  - reflexivity.
  - exact Nonempty.
  - exact Failed.
Qed.

Definition invalid_bit : fexpr VarOrder.T :=
  @Evalidif VarOrder.T (bit_constant false) (bit_constant false).
Definition distinct_property_choices :=
  F.update_choice F.zero_choice_witness (F.Cycle 0) [::]
    (F.ValidIfSite (F.PropertyEnable 0) [::]) (Fuint 1) [::true].

Example property_enable_and_predicate_are_independent :
  F.well_formed_choices distinct_property_choices /\
  expr_true distinct_property_choices (F.Cycle 0) [::] (F.PropertyEnable 0)
    [::] [::] invalid_bit C.empty_state /\
  ~ expr_true distinct_property_choices (F.Cycle 0) [::] (F.PropertyPredicate 0)
    [::] [::] invalid_bit C.empty_state.
Proof.
  split.
  - apply F.update_choice_well_formed; [exact F.zero_choice_witness_well_formed|reflexivity].
  - split.
    + split; vm_compute; reflexivity.
    + intros [_ Value]. vm_compute in Value. discriminate Value.
Qed.

Example invalid_predicate_is_not_universally_true :
  ~ local_property 0 distinct_property_choices (F.Cycle 0) [::]
    [::] [::] invalid_bit invalid_bit C.empty_state.
Proof.
  destruct property_enable_and_predicate_are_independent as [_ [Enable NotPredicate]].
  intros Property. exact (NotPredicate (Property Enable)).
Qed.

Print Assumptions invalid_free_expr_true_iff_legacy.
Print Assumptions invalid_free_all_instances_iff_legacy.
Print Assumptions invalid_free_reflexive_property.
Print Assumptions missing_root_state_rejects_property.
Print Assumptions failed_prefix_rejects_assumptions.
Print Assumptions property_enable_and_predicate_are_independent.
End LoFormalVerification.
