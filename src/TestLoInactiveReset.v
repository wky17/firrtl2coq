From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Import LoCircuit.LoCircuit.
Local Open Scope N_scope.

Definition inactive_self_register (v : VarOrder.T) t clk :=
  @mk_freg VarOrder.T v t clk
    (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T v)).
Definition no_reset_register (v : VarOrder.T) t clk :=
  @mk_freg VarOrder.T v t clk (@NRst VarOrder.T).

Example original_inactive_value_not_ready :
  ready (@Eref VarOrder.T 2) [::0;1] = false.
Proof. vm_compute. reflexivity. Qed.

(* This holds for arbitrary type environments and stores: no lookup of the
   inactive reset value, including the unavailable self-reference, is needed. *)
Lemma initialize_regs_inactive_self_reset v t clk tl initial te s rs :
  initialize_regs (@Sreg VarOrder.T (inactive_self_register v t clk) :: tl)
    initial te s rs =
  initialize_regs (@Sreg VarOrder.T (no_reset_register v t clk) :: tl)
    initial te s rs.
Proof.
  rewrite /inactive_self_register /no_reset_register /= /initialization_reset /= eqxx.
  by case: initial.
Qed.

Lemma initialization_active_reset_unchanged v t clk e :
  initialization_reset (@mk_freg VarOrder.T v t clk
    (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::true]) e)) =
  @Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::true]) e.
Proof. reflexivity. Qed.

Definition inactive_reset_circuit : circuit :=
  @Fcircuit VarOrder.T 10 [:: @FInmod VarOrder.T 10
    [:: @Finput VarOrder.T 0 Fclock; @Finput VarOrder.T 1 (Fuint 8);
        @Foutput VarOrder.T 3 (Fuint 8)]
    [:: @Sreg VarOrder.T (inactive_self_register 2 (Fuint 8) 0);
        @Sfcnct VarOrder.T 3 (@Eref VarOrder.T 2);
        @Sfcnct VarOrder.T 2 (@Eref VarOrder.T 1)]].

Definition inactive_reset_observe inputs next :=
  match run_circuit inactive_reset_circuit inputs with
  | Some result => match state_at [::] (final_state result) with
    | Some state => Some (Store.acc 2
        (if next then next_registers state else current_values state))
    | None => None end
  | None => None end.

Example inactive_self_reset_empty_initializes_zero :
  inactive_reset_observe [::(0,[::]);(1,[::])] true = Some (zeros 8).
Proof. vm_compute. reflexivity. Qed.

Example inactive_self_reset_first_observation :
  inactive_reset_observe [::(0,[::[::true]]);(1,[::from_nat 8 11])] false =
  Some (zeros 8).
Proof. vm_compute. reflexivity. Qed.

Example inactive_self_reset_next_value :
  inactive_reset_observe [::(0,[::[::true]]);(1,[::from_nat 8 11])] true =
  Some (from_nat 8 11).
Proof. vm_compute. reflexivity. Qed.

Example inactive_self_reset_second_observation :
  inactive_reset_observe
    [::(0,[::[::true];[::true]]);(1,[::from_nat 8 11;from_nat 8 22])] false =
  Some (from_nat 8 11).
Proof. vm_compute. reflexivity. Qed.

(* Preserve the established forced-reset convention for noncanonical reset
   values, rather than extending the patch to every false reset expression. *)
Example forced_constant_reset_still_initializes v clk :
  initialize_regs [:: @Sreg VarOrder.T (@mk_freg VarOrder.T v (Fuint 8) clk
    (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::false])
      (@Econst VarOrder.T (Fuint 8) (from_nat 8 5))))]
    None (TE.empty _) Store.empty Store.empty =
  Some (Store.upd v (from_nat 8 5) Store.empty,
        Store.upd v (from_nat 8 5) Store.empty).
Proof. by vm_compute. Qed.

Print Assumptions initialize_regs_inactive_self_reset.
Print Assumptions initialization_active_reset_unchanged.
