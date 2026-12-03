From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Local Open Scope N_scope.
Definition lit8 n := @Econst VarOrder.T (Fuint 8) (from_nat 8 n).
Definition low_false := @Econst VarOrder.T (Fuint 1) [::false].
Definition low_ref (v : VarOrder.T) := @Eref VarOrder.T v.
Definition wire_invalid_circuit : C.circuit := @Fcircuit VarOrder.T 10
  [:: @FInmod VarOrder.T 10
    [:: @Finput VarOrder.T 0 Fclock; @Foutput VarOrder.T 1 (Fuint 8)]
    [:: @Swire VarOrder.T 2 (Fuint 8); @Sinvalid VarOrder.T 2;
        @Sfcnct VarOrder.T 1 (low_ref 2)]].
Definition clock_once := [:: (0 : VarOrder.T, [::[::true]])].
Definition formal_observe choices circuit inputs signal :=
  match R.run_circuit choices circuit inputs with
  | Some result => option_map (fun st => Store.acc signal (C.current_values st))
      (C.state_at [::] (C.final_state result))
  | None => None end.
Definition wire_word choices word :=
  F.update_choice choices (F.Cycle 0) [::] (F.SinkSite 2) (Fuint 8) word.

Example invalid_wire_can_be_41 :
  formal_observe (wire_word F.zero_choice_witness (from_nat 8 41))
    wire_invalid_circuit clock_once 1 = Some (from_nat 8 41).
Proof. vm_compute. reflexivity. Qed.
Example invalid_wire_can_be_73 :
  formal_observe (wire_word F.zero_choice_witness (from_nat 8 73))
    wire_invalid_circuit clock_once 1 = Some (from_nat 8 73).
Proof. vm_compute. reflexivity. Qed.
Example invalid_wire_rejects_wrong_width :
  R.run_circuit (wire_word F.zero_choice_witness [::true])
    wire_invalid_circuit clock_once = None.
Proof. vm_compute. reflexivity. Qed.

Definition nested_validif_circuit : C.circuit := @Fcircuit VarOrder.T 10
  [:: @FInmod VarOrder.T 10
    [:: @Finput VarOrder.T 0 Fclock; @Foutput VarOrder.T 1 (Fuint 16)]
    [:: @Snode VarOrder.T 2 (@Eprim_binop VarOrder.T Bcat
          (@Evalidif VarOrder.T low_false (lit8 0))
          (@Evalidif VarOrder.T low_false (lit8 0)));
        @Sfcnct VarOrder.T 1 (low_ref 2)]].
Definition nested_choices :=
  F.update_choice
    (F.update_choice F.zero_choice_witness (F.Cycle 0) [::]
      (F.ValidIfSite (F.NodeBody 2) [::0%nat]) (Fuint 8) (from_nat 8 52))
    (F.Cycle 0) [::]
      (F.ValidIfSite (F.NodeBody 2) [::1%nat]) (Fuint 8) (from_nat 8 18).
Example two_nested_validif_sites_remain_distinct :
  formal_observe nested_choices nested_validif_circuit clock_once 1 =
    Some (from_nat 16 13330).
Proof. vm_compute. reflexivity. Qed.

Definition phased_choices : F.invalid_choices := fun phase _ _ t =>
  from_nat (sizeof_fgtyp t)
    (match phase with F.Initial => 9%nat | F.Cycle k => (41+k)%nat end).
Example initial_choices_have_a_separate_phase :
  formal_observe phased_choices wire_invalid_circuit [::(0,[::])] 1 =
  Some (from_nat 8 9).
Proof. vm_compute. reflexivity. Qed.
Example first_cycle_uses_index_zero :
  formal_observe phased_choices wire_invalid_circuit clock_once 1 =
  Some (from_nat 8 41).
Proof. vm_compute. reflexivity. Qed.
Example second_cycle_uses_index_one :
  formal_observe phased_choices wire_invalid_circuit
    [::(0,[::[::true];[::true]])] 1 = Some (from_nat 8 42).
Proof. vm_compute. reflexivity. Qed.
Example prefix_observation_phase :
  R.observation_phase clock_once = F.Cycle 0 /\
  R.observation_phase [::(0,[::[::true];[::true]])] = F.Cycle 1.
Proof. split; reflexivity. Qed.

Definition twin_invalid_circuit : C.circuit := @Fcircuit VarOrder.T 11
  [:: @FInmod VarOrder.T 11
    [:: @Finput VarOrder.T 0 Fclock; @Foutput VarOrder.T 1 (Fuint 8);
        @Foutput VarOrder.T 2 (Fuint 8)]
    [:: @Sinst VarOrder.T (@mk_finst VarOrder.T 3 10
          [:: @Finput VarOrder.T 4 Fclock; @Foutput VarOrder.T 5 (Fuint 8)]);
        @Sinst VarOrder.T (@mk_finst VarOrder.T 6 10
          [:: @Finput VarOrder.T 7 Fclock; @Foutput VarOrder.T 8 (Fuint 8)]);
        @Sfcnct VarOrder.T 4 (low_ref 0); @Sfcnct VarOrder.T 7 (low_ref 0);
        @Sfcnct VarOrder.T 1 (low_ref 5); @Sfcnct VarOrder.T 2 (low_ref 8)];
    @FInmod VarOrder.T 10
      [:: @Finput VarOrder.T 0 Fclock; @Foutput VarOrder.T 1 (Fuint 8)]
      [:: @Swire VarOrder.T 2 (Fuint 8); @Sinvalid VarOrder.T 2;
          @Sfcnct VarOrder.T 1 (low_ref 2)]].
Definition twin_choices :=
  F.update_choice
    (F.update_choice F.zero_choice_witness (F.Cycle 0) [::3]
      (F.SinkSite 2) (Fuint 8) (from_nat 8 11))
    (F.Cycle 0) [::6] (F.SinkSite 2) (Fuint 8) (from_nat 8 22).
Example invalid_sources_are_instance_local :
  (formal_observe twin_choices twin_invalid_circuit clock_once 1,
   formal_observe twin_choices twin_invalid_circuit clock_once 2) =
  (Some (from_nat 8 11),Some (from_nat 8 22)).
Proof. vm_compute. reflexivity. Qed.

Definition invalid_register_circuit : C.circuit := @Fcircuit VarOrder.T 10
  [:: @FInmod VarOrder.T 10
    [:: @Finput VarOrder.T 0 Fclock; @Foutput VarOrder.T 1 (Fuint 8)]
    [:: @Sreg VarOrder.T (@mk_freg VarOrder.T 2 (Fuint 8) 0 (@NRst VarOrder.T));
        @Sinvalid VarOrder.T 2; @Sfcnct VarOrder.T 1 (low_ref 2)]].
Example invalid_register_updates_only_next_cycle :
  formal_observe phased_choices invalid_register_circuit
    [::(0,[::[::true];[::true]])] 1 = Some (from_nat 8 41).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions R.execute_samples_append.
Print Assumptions invalid_wire_can_be_41.
Print Assumptions two_nested_validif_sites_remain_distinct.
