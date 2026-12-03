From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr.

Module TestLoFormalExpr.
Module F := LoFormalExpr.LoFormalExpr.
Module C := LoCircuit.LoCircuit.
Definition uint w bs : fexpr VarOrder.T := @Econst VarOrder.T (Fuint w) bs.
Definition no : fexpr VarOrder.T := uint 1 [::false].
Definition yes : fexpr VarOrder.T := uint 1 [::true].
Definition payload : fexpr VarOrder.T := uint 2 [::false;false].
Definition invalid_word : fexpr VarOrder.T := @Evalidif VarOrder.T no payload.
Definition root := F.NodeBody (N.of_nat 7).
Definition empty_types := TE.empty fgtyp.

(* No zero default is fixed by the formal interface: this fixture selects a
   nonzero arbitrary two-bit word at the exact false-validif occurrence. *)
Definition first_choices := F.update_choice F.zero_choice_witness (F.Cycle 0)
  [::] (F.ValidIfSite root [::]) (Fuint 2) [::true;false].

Example false_validif_nonzero :
  F.formal_value first_choices (F.Cycle 0) [::] root invalid_word
    Store.empty empty_types = Some [::true;false].
Proof. vm_compute. reflexivity. Qed.

Example false_validif_bad_width_rejected :
  F.formal_value (fun _ _ _ _ => [::true]) (F.Cycle 0) [::] root invalid_word
    Store.empty empty_types = None.
Proof. vm_compute. reflexivity. Qed.

Definition nested : fexpr VarOrder.T := @Evalidif VarOrder.T yes invalid_word.
Definition nested_choices := F.update_choice F.zero_choice_witness (F.Cycle 0)
  [::] (F.ValidIfSite root [::1]) (Fuint 2) [::false;true].

Example nested_validif_uses_payload_occurrence :
  F.formal_value nested_choices (F.Cycle 0) [::] root nested
    Store.empty empty_types = Some [::false;true].
Proof. vm_compute. reflexivity. Qed.

Definition nested_both_false : fexpr VarOrder.T := @Evalidif VarOrder.T no invalid_word.
Definition nested_both_choices := F.update_choice nested_choices (F.Cycle 0)
  [::] (F.ValidIfSite root [::]) (Fuint 2) [::true;true].

Example nested_false_occurrences_do_not_alias :
  F.formal_value nested_both_choices (F.Cycle 0) [::] root nested_both_false
    Store.empty empty_types = Some [::true;true] /\
  F.formal_value_at nested_both_choices (F.Cycle 0) [::] root [::1] invalid_word
    Store.empty empty_types = Some [::false;true].
Proof. vm_compute. split; reflexivity. Qed.

Definition siblings := @Eprim_binop VarOrder.T Bcat invalid_word invalid_word.
Definition sibling_choices :=
  F.update_choice
    (F.update_choice F.zero_choice_witness (F.Cycle 0) [::]
      (F.ValidIfSite root [::0]) (Fuint 2) [::true;false])
    (F.Cycle 0) [::] (F.ValidIfSite root [::1]) (Fuint 2) [::false;true].

Example sibling_validifs_are_independent :
  F.formal_value sibling_choices (F.Cycle 0) [::] root siblings
    Store.empty empty_types = Some [::false;true;true;false].
Proof. vm_compute. reflexivity. Qed.

Definition independent_instances :=
  F.update_choice
    (F.update_choice F.zero_choice_witness (F.Cycle 0) [::(N.of_nat 10)]
      (F.ValidIfSite root [::]) (Fuint 2) [::true;false])
    (F.Cycle 0) [::(N.of_nat 11)] (F.ValidIfSite root [::]) (Fuint 2) [::false;true].

Example repeated_module_instances_are_independent :
  F.formal_value independent_instances (F.Cycle 0) [::(N.of_nat 10)] root invalid_word
    Store.empty empty_types = Some [::true;false] /\
  F.formal_value independent_instances (F.Cycle 0) [::(N.of_nat 11)] root invalid_word
    Store.empty empty_types = Some [::false;true].
Proof. vm_compute. split; reflexivity. Qed.

Definition distinct_phases :=
  F.update_choice
    (F.update_choice F.zero_choice_witness F.Initial [::]
      (F.ValidIfSite root [::]) (Fuint 2) [::true;false])
    (F.Cycle 0) [::] (F.ValidIfSite root [::]) (Fuint 2) [::false;true].

Example initial_is_not_cycle_zero :
  F.formal_value distinct_phases F.Initial [::] root invalid_word
    Store.empty empty_types = Some [::true;false] /\
  F.formal_value distinct_phases (F.Cycle 0) [::] root invalid_word
    Store.empty empty_types = Some [::false;true].
Proof. vm_compute. split; reflexivity. Qed.

Example repeated_same_site_evaluation_is_stable choices phase path site t :
  F.choose_value choices phase path site t = F.choose_value choices phase path site t.
Proof. reflexivity. Qed.

Definition expr_invalid_free : fexpr VarOrder.T :=
  @Emux VarOrder.T yes
    (@Eprim_binop VarOrder.T Badd (uint 2 [::true;false]) payload)
    (@Eprim_binop VarOrder.T Bsub payload (uint 2 [::true;false])).

Example invalid_free_fixture_agrees_with_legacy choices phase path :
  F.formal_value choices phase path root expr_invalid_free Store.empty empty_types =
    Some (C.value expr_invalid_free Store.empty empty_types).
Proof. apply F.invalid_free_value. reflexivity. Qed.

Print Assumptions F.invalid_free_agreement.
Print Assumptions F.any_width_correct_word_is_selectable.
Print Assumptions F.distinct_sites_select_independent_words.
Print Assumptions F.well_formed_expression_total.
Print Assumptions false_validif_nonzero.
Print Assumptions sibling_validifs_are_independent.
End TestLoFormalExpr.
