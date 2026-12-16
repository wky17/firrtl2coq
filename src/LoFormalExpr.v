From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.

(* An additional formal API.  The deterministic LoCircuit API is unchanged.
   Every invalid occurrence has a structural identity, stable throughout one
   cycle.  No choice is allocated according to evaluation/worklist order. *)
Module LoFormalExpr.
Module C := LoCircuit.LoCircuit.
Module L := LoFirrtl.

Inductive formal_phase := Initial | Cycle (index : nat).
Inductive expr_root :=
| NodeBody (sink : VarOrder.T)
| ConnectionBody (sink : VarOrder.T)
| RegisterResetCondition (sink : VarOrder.T)
| RegisterResetValue (sink : VarOrder.T)
| PropertyEnable (property : nat)
| PropertyPredicate (property : nat).
Inductive invalid_site :=
| SinkSite (sink : VarOrder.T)
| ValidIfSite (root : expr_root) (children : seq nat).

Definition invalid_choices :=
  formal_phase -> C.path -> invalid_site -> fgtyp -> bits.

Definition formal_phase_eq_dec (x y : formal_phase) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition expr_root_eq_dec (x y : expr_root) : {x = y} + {x <> y}.
Proof. decide equality; first [apply N.eq_dec | apply Nat.eq_dec]. Defined.
Definition invalid_site_eq_dec (x y : invalid_site) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply N.eq_dec | apply expr_root_eq_dec |
    apply List.list_eq_dec; apply Nat.eq_dec].
Defined.

(* A single-site update is useful both for counterexample witnesses and for
   proving that one choice cannot constrain a distinct named source. *)
Definition update_choice (choices : invalid_choices) phase path site t word : invalid_choices :=
  fun phase' path' site' t' =>
    if invalid_site_eq_dec site' site then
      if formal_phase_eq_dec phase' phase then
        if List.list_eq_dec N.eq_dec path' path then
          if fgtyp_eqn t' t then word else choices phase' path' site' t'
        else choices phase' path' site' t'
      else choices phase' path' site' t'
    else choices phase' path' site' t'.

Lemma update_choice_here choices phase path site t word :
  update_choice choices phase path site t word phase path site t = word.
Proof.
  unfold update_choice.
  destruct (invalid_site_eq_dec site site); last contradiction.
  destruct (formal_phase_eq_dec phase phase); last contradiction.
  destruct (List.list_eq_dec N.eq_dec path path); last contradiction.
  rewrite fgtyp_eqn_refl. reflexivity.
Qed.

Lemma update_choice_other_site choices phase path site t word phase' path' site' t' :
  site' <> site ->
  update_choice choices phase path site t word phase' path' site' t' =
    choices phase' path' site' t'.
Proof.
  intros Different. unfold update_choice.
  destruct (invalid_site_eq_dec site' site); [contradiction|reflexivity].
Qed.

Lemma update_choice_other_phase choices phase path site t word phase' path' site' t' :
  phase' <> phase ->
  update_choice choices phase path site t word phase' path' site' t' =
    choices phase' path' site' t'.
Proof.
  intros Different. unfold update_choice.
  destruct (invalid_site_eq_dec site' site); [|reflexivity].
  destruct (formal_phase_eq_dec phase' phase); [contradiction|reflexivity].
Qed.

Lemma update_choice_other_instance choices phase path site t word phase' path' site' t' :
  path' <> path ->
  update_choice choices phase path site t word phase' path' site' t' =
    choices phase' path' site' t'.
Proof.
  intros Different. unfold update_choice.
  destruct (invalid_site_eq_dec site' site); [|reflexivity].
  destruct (formal_phase_eq_dec phase' phase); [|reflexivity].
  destruct (List.list_eq_dec N.eq_dec path' path); [contradiction|reflexivity].
Qed.

Definition well_formed_choices (choices : invalid_choices) : Prop :=
  forall phase path site t, C.explicit t = true ->
    size (choices phase path site t) = sizeof_fgtyp t.

Definition choose_value (choices : invalid_choices) phase path site t : option bits :=
  let word := choices phase path site t in
  if C.explicit t && (size word == sizeof_fgtyp t) then Some word else None.

Lemma choose_value_exact choices phase path site t word :
  C.explicit t = true ->
  choices phase path site t = word ->
  size word = sizeof_fgtyp t ->
  choose_value choices phase path site t = Some word.
Proof. intros Typ Value Width. unfold choose_value. rewrite Typ Value Width eqxx. reflexivity. Qed.

Lemma choose_value_width choices phase path site t word :
  choose_value choices phase path site t = Some word ->
  C.explicit t = true /\ size word = sizeof_fgtyp t.
Proof.
  unfold choose_value. case E: (C.explicit t &&
    (size (choices phase path site t) == sizeof_fgtyp t)); last discriminate.
  intros Value. inversion Value; subst word. move/andP: E => [Typ /eqP Width].
  exact (conj Typ Width).
Qed.

Lemma well_formed_choose_value choices phase path site t :
  well_formed_choices choices -> C.explicit t = true ->
  choose_value choices phase path site t = Some (choices phase path site t).
Proof.
  intros Well Typ. apply choose_value_exact; [exact Typ|reflexivity|].
  exact (Well phase path site t Typ).
Qed.

Lemma update_choice_well_formed choices phase path site t word :
  well_formed_choices choices -> size word = sizeof_fgtyp t ->
  well_formed_choices (update_choice choices phase path site t word).
Proof.
  intros Well Width phase' path' site' t' Typ. unfold update_choice.
  destruct (invalid_site_eq_dec site' site); [|exact (Well _ _ _ _ Typ)].
  destruct (formal_phase_eq_dec phase' phase); [|exact (Well _ _ _ _ Typ)].
  destruct (List.list_eq_dec N.eq_dec path' path); [|exact (Well _ _ _ _ Typ)].
  case Equal: (fgtyp_eqn t' t); last exact (Well _ _ _ _ Typ).
  apply fgtyp_eqn_eq in Equal. subst t'. exact Width.
Qed.

(* This policy is a witness of inhabitation, not a restriction on the universally
   quantified formal choices.  update_choice can install any word of the right
   width at any one source while preserving well-formedness. *)
Definition zero_choice_witness : invalid_choices := fun _ _ _ t => C.zeros_of t.
Lemma zero_choice_witness_well_formed : well_formed_choices zero_choice_witness.
Proof. intros phase path site t _. unfold zero_choice_witness, C.zeros_of. apply size_zeros. Qed.

Lemma any_width_correct_word_is_selectable phase path site t word :
  C.explicit t = true -> size word = sizeof_fgtyp t ->
  exists choices, well_formed_choices choices /\
    choose_value choices phase path site t = Some word.
Proof.
  intros Typ Width.
  exists (update_choice zero_choice_witness phase path site t word). split.
  - apply update_choice_well_formed; [exact zero_choice_witness_well_formed|exact Width].
  - apply choose_value_exact; [exact Typ|apply update_choice_here|exact Width].
Qed.

Lemma distinct_sites_select_independent_words phase path site1 site2 t word1 word2 :
  site1 <> site2 -> C.explicit t = true ->
  size word1 = sizeof_fgtyp t -> size word2 = sizeof_fgtyp t ->
  exists choices, well_formed_choices choices /\
    choose_value choices phase path site1 t = Some word1 /\
    choose_value choices phase path site2 t = Some word2.
Proof.
  intros Different Typ Width1 Width2.
  exists (update_choice
    (update_choice zero_choice_witness phase path site1 t word1)
      phase path site2 t word2). split.
  - apply update_choice_well_formed; [|exact Width2].
    apply update_choice_well_formed; [exact zero_choice_witness_well_formed|exact Width1].
  - split.
    + apply choose_value_exact; [exact Typ| |exact Width1].
      rewrite update_choice_other_site; [apply update_choice_here|exact Different].
    + apply choose_value_exact; [exact Typ|apply update_choice_here|exact Width2].
Qed.

(* Child indices: unary/cast = 0, binary = 0/1, mux = 0/1/2,
   validif condition/payload = 0/1.  The validif choice uses the path to
   the validif itself, not the payload path or outer assignment width. *)
Fixpoint formal_value_at (choices : invalid_choices) phase path root children
  (e : fexpr VarOrder.T) (s : Store.t) (te : TE.env) : option bits :=
  let descend n e := formal_value_at choices phase path root (children ++ [::n]) e s te in
  match e with
  | Econst t word => Some (match t with
      | Fuint w => zext (w - size word) word
      | Fsint w => sext (w - size word) word
      | _ => word end)
  | Eref v => Some (Store.acc v s)
  | Ecast op e => match descend 0 e with
      | Some word => Some (match op with AsUInt | AsSInt => word
                          | AsClock | AsAsync => [::lsb word] end)
      | None => None end
  | Eprim_unop op e => match descend 0 e with
      | Some word => Some (L.eunop_op op (L.type_of_fexpr e te) word)
      | None => None end
  | Eprim_binop op a b => match descend 0 a, descend 1 b with
      | Some va, Some vb => Some (L.ebinop_op op
          (L.type_of_fexpr a te) (L.type_of_fexpr b te) va vb)
      | _, _ => None end
  | Emux cond a b => match descend 0 cond, descend 1 a, descend 2 b with
      | Some vc, Some va, Some vb =>
        Some (match L.type_of_fexpr a te, L.type_of_fexpr b te with
          | Fuint wa, Fuint wb => if ~~ is_zero vc then zext (Nat.max wa wb - wa) va
                                else zext (Nat.max wa wb - wb) vb
          | Fsint wa, Fsint wb => if ~~ is_zero vc then sext (Nat.max wa wb - wa) va
                                else sext (Nat.max wa wb - wb) vb
          | _, _ => [::] end)
      | _, _, _ => None end
  | Evalidif cond payload => match descend 0 cond, descend 1 payload with
      | Some vc, Some vp => if is_zero vc
          then choose_value choices phase path (ValidIfSite root children)
                 (L.type_of_fexpr payload te)
          else Some vp
      | _, _ => None end
  end.

Definition formal_value choices phase path root e s te :=
  formal_value_at choices phase path root [::] e s te.

Fixpoint explicit_invalid_payload_types (e : fexpr VarOrder.T) te : bool :=
  match e with
  | Econst _ _ | Eref _ => true
  | Ecast _ e | Eprim_unop _ e => explicit_invalid_payload_types e te
  | Eprim_binop _ a b => explicit_invalid_payload_types a te && explicit_invalid_payload_types b te
  | Emux c a b => explicit_invalid_payload_types c te &&
      explicit_invalid_payload_types a te && explicit_invalid_payload_types b te
  | Evalidif c payload => explicit_invalid_payload_types c te &&
      explicit_invalid_payload_types payload te && C.explicit (L.type_of_fexpr payload te)
  end.

Lemma well_formed_expression_total (e : fexpr VarOrder.T) te :
  explicit_invalid_payload_types e te = true ->
  forall choices, well_formed_choices choices ->
  forall phase path root children s,
    exists word, formal_value_at choices phase path root children e s te = Some word.
Proof.
  induction e as [t word|op e IH|op e IH|op a IHa b IHb|
    c IHc a IHa b IHb|c IHc payload IHp|v]; simpl.
  - intros _ choices Well phase path root children s. eexists; reflexivity.
  - intros Typ choices Well phase path root children s.
    destruct (IH Typ choices Well phase path root (children ++ [::0]) s) as [word Value].
    rewrite Value. eexists; reflexivity.
  - intros Typ choices Well phase path root children s.
    destruct (IH Typ choices Well phase path root (children ++ [::0]) s) as [word Value].
    rewrite Value. eexists; reflexivity.
  - move/andP => [TypA TypB]. intros choices Well phase path root children s.
    destruct (IHa TypA choices Well phase path root (children ++ [::0]) s) as [va ValueA].
    destruct (IHb TypB choices Well phase path root (children ++ [::1]) s) as [vb ValueB].
    rewrite ValueA ValueB. eexists; reflexivity.
  - move/andP => [/andP [TypC TypA] TypB]. intros choices Well phase path root children s.
    destruct (IHc TypC choices Well phase path root (children ++ [::0]) s) as [vc ValueC].
    destruct (IHa TypA choices Well phase path root (children ++ [::1]) s) as [va ValueA].
    destruct (IHb TypB choices Well phase path root (children ++ [::2]) s) as [vb ValueB].
    rewrite ValueC ValueA ValueB. eexists; reflexivity.
  - move/andP => [/andP [TypC TypP] Explicit]. intros choices Well phase path root children s.
    destruct (IHc TypC choices Well phase path root (children ++ [::0]) s) as [vc ValueC].
    destruct (IHp TypP choices Well phase path root (children ++ [::1]) s) as [vp ValueP].
    rewrite ValueC ValueP.
    destruct (is_zero vc).
    + rewrite (well_formed_choose_value choices phase path
        (ValidIfSite root children) (L.type_of_fexpr payload te) Well Explicit).
      eexists; reflexivity.
    + eexists; reflexivity.
  - intros _ choices Well phase path root children s. eexists; reflexivity.
Qed.

Lemma false_validif_value choices phase path root children cond payload s te vc vp :
  formal_value_at choices phase path root (children ++ [::0]) cond s te = Some vc ->
  formal_value_at choices phase path root (children ++ [::1]) payload s te = Some vp ->
  is_zero vc = true ->
  formal_value_at choices phase path root children
    (@Evalidif VarOrder.T cond payload) s te =
    choose_value choices phase path (ValidIfSite root children) (L.type_of_fexpr payload te).
Proof. intros Cond Payload Zero. simpl. rewrite Cond Payload Zero. reflexivity. Qed.

Lemma true_validif_value choices phase path root children cond payload s te vc vp :
  formal_value_at choices phase path root (children ++ [::0]) cond s te = Some vc ->
  formal_value_at choices phase path root (children ++ [::1]) payload s te = Some vp ->
  is_zero vc = false ->
  formal_value_at choices phase path root children
    (@Evalidif VarOrder.T cond payload) s te = Some vp.
Proof. intros Cond Payload Zero. simpl. rewrite Cond Payload Zero. reflexivity. Qed.

(* With no Evalidif, no choices can be consulted. *)
Fixpoint invalid_free (e : fexpr VarOrder.T) : bool := match e with
  | Econst _ _ | Eref _ => true
  | Ecast _ e | Eprim_unop _ e => invalid_free e
  | Eprim_binop _ a b => invalid_free a && invalid_free b
  | Emux c a b => invalid_free c && invalid_free a && invalid_free b
  | Evalidif _ _ => false end.

Lemma invalid_free_agreement (e : fexpr VarOrder.T) :
  invalid_free e = true ->
  forall choices phase path root children s te rs,
  exists word,
    formal_value_at choices phase path root children e s te = Some word /\
    L.eval_fexpr e rs s te [::] [::]
      (TE.empty _) (TE.empty _) (TE.empty _) = (rs, word).
Proof.
  induction e as [t word|op e IH|op e IH|op a IHa b IHb|
    c IHc a IHa b IHb|c IHc payload IHp|v]; simpl.
  - intros _ choices phase path root children s te rs. eexists. split; reflexivity.
  - intros Free choices phase path root children s te rs.
    destruct (IH Free choices phase path root (children ++ [::0]) s te rs)
      as [word [Formal Legacy]].
    destruct op; rewrite Formal Legacy; eexists; split; reflexivity.
  - intros Free choices phase path root children s te rs.
    destruct (IH Free choices phase path root (children ++ [::0]) s te rs)
      as [word [Formal Legacy]].
    rewrite Formal Legacy. eexists; split; reflexivity.
  - move/andP => [FreeA FreeB]. intros choices phase path root children s te rs.
    destruct (IHa FreeA choices phase path root (children ++ [::0]) s te rs)
      as [va [FormalA LegacyA]].
    destruct (IHb FreeB choices phase path root (children ++ [::1]) s te rs)
      as [vb [FormalB LegacyB]].
    rewrite FormalA FormalB LegacyA LegacyB. eexists; split; reflexivity.
  - move/andP => [/andP [FreeC FreeA] FreeB].
    intros choices phase path root children s te rs.
    destruct (IHc FreeC choices phase path root (children ++ [::0]) s te rs)
      as [vc [FormalC LegacyC]].
    destruct (IHa FreeA choices phase path root (children ++ [::1]) s te rs)
      as [va [FormalA LegacyA]].
    destruct (IHb FreeB choices phase path root (children ++ [::2]) s te rs)
      as [vb [FormalB LegacyB]].
    rewrite FormalC FormalA FormalB LegacyC LegacyA LegacyB.
    eexists. split; reflexivity.
  - discriminate.
  - intros _ choices phase path root children s te rs. eexists. split; reflexivity.
Qed.

Corollary invalid_free_value e choices phase path root s te :
  invalid_free e = true ->
  formal_value choices phase path root e s te = Some (C.value e s te).
Proof.
  intros Free.
  destruct (invalid_free_agreement e Free choices phase path root [::] s te Store.empty)
    as [word [Formal Legacy]].
  unfold formal_value, C.value. rewrite Legacy. exact Formal.
Qed.

End LoFormalExpr.
