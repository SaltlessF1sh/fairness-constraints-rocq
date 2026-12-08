From Stdlib Require Import Bool List Arith Lia.
Import ListNotations.

(* ========================================================================= *)
(* Formal Verification in Rocq (Coq 9.0) of Partial / Selective Constraint   *)
(* Relaxation for Classifier Fairness (Generalizing Section 4 / Figure 1 of  *)
(* Cooper & Bousdira, CP 2026).                                              *)
(*                                                                           *)
(* Fully verified: zero unproven obligations, Closed under global context.   *)
(*                                                                           *)
(* Contents:                                                                 *)
(*   1. Core finite-feature definitions (WeakAXp, AXp, PI, FTU, Exist, Univ) *)
(*      and constructive finite maximization lemmas (no classical axioms).   *)
(*   2. No-Cross Product Equivalence (FTU <-> ExistFair <-> UnivFair).       *)
(*   3. Regime A1: No-cross C1, selectively relaxing pure-P C2               *)
(*      (Generalized Prop 10 & Prop 13 + Exist_down / Univ_down).            *)
(*   4. Regime A2: No-cross C1, selectively relaxing pure-N C2               *)
(*      (Generalized Prop 11a & Prop 11b + Exist_down / Univ_down).          *)
(*   5. Regime D : Safe Component Pruning (component K disjoint from V(k))   *)
(*      (Exact AXp/PI & FTU/Exist/Univ bidirectional invariance).            *)
(*   6. Regime C1: Arbitrary cross C1, variable-disjoint pure-P C2(P2)       *)
(*      (Generalized Prop 13 Unfair_up unconditionally; FTU decoupling &     *)
(*       exact bidirectional AXp/PI/Exist/Univ invariance under FTU;         *)
(*       Exist_down & Univ_down unconditionally).                            *)
(*   7. Regime C2 (Singleton freeze): Disjoint pure-N C2 with |F2| = 1       *)
(*      (Fair_up, Unfair_up, Univ_down unconditionally).                     *)
(*   8. Machine-checked Boolean decision procedures (proven sound/complete)  *)
(*      verifying all 6 minimal sharp counterexamples:                       *)
(*      B1 Exist_down (n=4), B1 Univ_down (n=4),                             *)
(*      B2 Exist_down (n=3), B2 Univ_down (n=3),                             *)
(*      C2 Exist_down (n=4, |N2|=1), C2 Univ_down (n=5, |N2|=2).             *)
(* ========================================================================= *)

Definition Inst := nat -> bool.
Definition Sub  := nat -> bool.

Definition agree_n (n : nat) (x y : Inst) : Prop :=
  forall i, i < n -> x i = y i.

Definition ext_inst (n : nat) (f : Inst -> bool) : Prop :=
  forall x y, agree_n n x y -> f x = f y.

Definition agree_on (n : nat) (S : Sub) (x y : Inst) : Prop :=
  forall i, i < n -> S i = true -> x i = y i.

Definition sub_le (n : nat) (A B : Sub) : Prop :=
  forall i, i < n -> A i = true -> B i = true.

Definition sub_eq (n : nat) (A B : Sub) : Prop :=
  forall i, i < n -> A i = B i.

Definition sub_lt (n : nat) (A B : Sub) : Prop :=
  sub_le n A B /\ exists i, i < n /\ A i = false /\ B i = true.

Definition is_fair_sub (n : nat) (isP : nat -> bool) (S : Sub) : Prop :=
  forall i, i < n -> S i = true -> isP i = false.

Definition is_unfair_sub (n : nat) (isP : nat -> bool) (S : Sub) : Prop :=
  exists i, i < n /\ S i = true /\ isP i = true.

Definition cov_le (n : nat) (F : Inst -> bool) (x : Inst) (A B : Sub) : Prop :=
  forall y, F y = true -> agree_on n A x y -> agree_on n B x y.

Definition cov_eq (n : nat) (F : Inst -> bool) (x : Inst) (A B : Sub) : Prop :=
  cov_le n F x A B /\ cov_le n F x B A.

Definition cov_lt (n : nat) (F : Inst -> bool) (x : Inst) (A B : Sub) : Prop :=
  cov_le n F x A B /\ exists y, F y = true /\ agree_on n B x y /\ ~ agree_on n A x y.

Definition WeakAXp (n : nat) (F kappa : Inst -> bool) (x : Inst) (S : Sub) : Prop :=
  forall y, F y = true -> agree_on n S x y -> kappa y = kappa x.

Definition AXp (n : nat) (F kappa : Inst -> bool) (x : Inst) (S : Sub) : Prop :=
  WeakAXp n F kappa x S /\ forall T, sub_lt n T S -> ~ WeakAXp n F kappa x T.

Definition PI_exp (n : nat) (F kappa : Inst -> bool) (x : Inst) (S : Sub) : Prop :=
  AXp n F kappa x S /\ forall T, AXp n F kappa x T -> ~ cov_lt n F x S T.

Definition HasFairPI (n : nat) (isP : nat -> bool) (F kappa : Inst -> bool) (x : Inst) : Prop :=
  exists S, PI_exp n F kappa x S /\ is_fair_sub n isP S.

Definition HasUnfairPI (n : nat) (isP : nat -> bool) (F kappa : Inst -> bool) (x : Inst) : Prop :=
  exists S, PI_exp n F kappa x S /\ is_unfair_sub n isP S.

Definition ConstrainedFTU (n : nat) (isP : nat -> bool) (F kappa : Inst -> bool) : Prop :=
  forall x y, F x = true -> F y = true ->
    (forall i, i < n -> isP i = false -> x i = y i) -> kappa x = kappa y.

Definition ExistFair (n : nat) (isP : nat -> bool) (F kappa : Inst -> bool) : Prop :=
  ConstrainedFTU n isP F kappa /\ forall x, F x = true -> HasFairPI n isP F kappa x.

Definition UnivFair (n : nat) (isP : nat -> bool) (F kappa : Inst -> bool) : Prop :=
  ConstrainedFTU n isP F kappa /\ forall x, F x = true -> ~ HasUnfairPI n isP F kappa x.

(* Mask operations *)
Definition splice (mask : nat -> bool) (x y : Inst) : Inst :=
  fun i => if mask i then x i else y i.

Definition sub_inter (S mask : Sub) : Sub := fun i => S i && mask i.
Definition sub_diff  (S mask : Sub) : Sub := fun i => S i && negb (mask i).
Definition sub_union (S mask : Sub) : Sub := fun i => S i || mask i.

Definition product_split (n : nat) (mask : nat -> bool) (F : Inst -> bool) : Prop :=
  forall x y, F x = true -> F y = true -> F (splice mask x y) = true.

Definition free_on (n : nat) (mask : nat -> bool) (F : Inst -> bool) : Prop :=
  forall x y, F x = true -> F (splice mask y x) = true.

Definition depends_on (n : nat) (mask : nat -> bool) (C : Inst -> bool) : Prop :=
  forall x y, (forall i, i < n -> mask i = true -> x i = y i) -> C x = C y.

Definition indep_on (n : nat) (mask : nat -> bool) (F kappa : Inst -> bool) : Prop :=
  forall x y, F x = true -> F y = true ->
    (forall i, i < n -> mask i = false -> x i = y i) -> kappa x = kappa y.

Definition conj_space (F C : Inst -> bool) : Inst -> bool :=
  fun x => F x && C x.

(* ========================================================================= *)
(* Section 1: Constructive Finite Enumeration & Decidability                 *)
(* ========================================================================= *)

Definition set_bit (m : nat) (b : bool) (v : nat -> bool) (i : nat) : bool :=
  if i =? m then b else v i.

Fixpoint all_vecs (n : nat) : list (nat -> bool) :=
  match n with
  | 0 => [fun _ => false]
  | S m =>
      let prev := all_vecs m in
      map (set_bit m false) prev ++ map (set_bit m true) prev
  end.

Lemma all_vecs_complete : forall n (x : nat -> bool),
  exists v, In v (all_vecs n) /\ agree_n n v x.
Proof.
  induction n as [|m IH]; intro x.
  - exists (fun _ => false). split; [left; reflexivity | intros i Hi; lia].
  - destruct (IH x) as [v [Hv Hag]].
    destruct (x m) eqn:Hxm.
    + exists (set_bit m true v).
      split.
      * simpl. apply in_or_app; right; apply in_map; exact Hv.
      * intros i Hi. unfold set_bit. destruct (Nat.eqb_spec i m) as [->|Hne]; [symmetry; exact Hxm|].
        apply Hag; lia.
    + exists (set_bit m false v).
      split.
      * simpl. apply in_or_app; left; apply in_map; exact Hv.
      * intros i Hi. unfold set_bit. destruct (Nat.eqb_spec i m) as [->|Hne]; [symmetry; exact Hxm|].
        apply Hag; lia.
Qed.

Definition agree_on_b (n : nat) (S : Sub) (x y : Inst) : bool :=
  forallb (fun i => implb (S i) (Bool.eqb (x i) (y i))) (seq 0 n).

Lemma agree_on_b_spec : forall n S x y,
  agree_on_b n S x y = true <-> agree_on n S x y.
Proof.
  intros n S x y. unfold agree_on_b, agree_on.
  rewrite forallb_forall. split.
  - intros H i Hi HSi.
    assert (Hin : In i (seq 0 n)) by (apply in_seq; lia).
    specialize (H i Hin). rewrite HSi in H. simpl in H.
    apply Bool.eqb_prop; exact H.
  - intros H i Hin. apply in_seq in Hin.
    destruct (S i) eqn:HSi; [|reflexivity].
    simpl. apply Bool.eqb_true_iff. apply H; [lia | exact HSi].
Qed.

Definition sub_le_b (n : nat) (A B : Sub) : bool :=
  forallb (fun i => implb (A i) (B i)) (seq 0 n).

Lemma sub_le_b_spec : forall n A B,
  sub_le_b n A B = true <-> sub_le n A B.
Proof.
  intros n A B. unfold sub_le_b, sub_le.
  rewrite forallb_forall. split.
  - intros H i Hi HAi.
    assert (Hin : In i (seq 0 n)) by (apply in_seq; lia).
    specialize (H i Hin). rewrite HAi in H. exact H.
  - intros H i Hin. apply in_seq in Hin.
    destruct (A i) eqn:HAi; [|reflexivity].
    apply H; [lia | exact HAi].
Qed.

Definition sub_lt_b (n : nat) (A B : Sub) : bool :=
  sub_le_b n A B && existsb (fun i => negb (A i) && B i) (seq 0 n).

Lemma sub_lt_b_spec : forall n A B,
  sub_lt_b n A B = true <-> sub_lt n A B.
Proof.
  intros n A B. unfold sub_lt_b, sub_lt.
  rewrite andb_true_iff, sub_le_b_spec, existsb_exists. split.
  - intros [Hle [i [Hin Hbi]]]. apply in_seq in Hin.
    rewrite andb_true_iff, negb_true_iff in Hbi.
    split; [exact Hle | exists i; intuition lia].
  - intros [Hle [i [Hi [HA HB]]]].
    split; [exact Hle | exists i; split; [apply in_seq; lia | rewrite HA, HB; reflexivity]].
Qed.

Definition is_fair_sub_b (n : nat) (isP : nat -> bool) (S : Sub) : bool :=
  forallb (fun i => implb (S i) (negb (isP i))) (seq 0 n).

Lemma is_fair_sub_b_spec : forall n isP S,
  is_fair_sub_b n isP S = true <-> is_fair_sub n isP S.
Proof.
  intros n isP S. unfold is_fair_sub_b, is_fair_sub.
  rewrite forallb_forall. split.
  - intros H i Hi HSi.
    assert (Hin : In i (seq 0 n)) by (apply in_seq; lia).
    specialize (H i Hin). rewrite HSi in H. simpl in H.
    apply negb_true_iff; exact H.
  - intros H i Hin. apply in_seq in Hin.
    destruct (S i) eqn:HSi; [|reflexivity].
    simpl. apply negb_true_iff. apply H; [lia | exact HSi].
Qed.

Definition is_unfair_sub_b (n : nat) (isP : nat -> bool) (S : Sub) : bool :=
  existsb (fun i => S i && isP i) (seq 0 n).

Lemma is_unfair_sub_b_spec : forall n isP S,
  is_unfair_sub_b n isP S = true <-> is_unfair_sub n isP S.
Proof.
  intros n isP S. unfold is_unfair_sub_b, is_unfair_sub.
  rewrite existsb_exists. split.
  - intros [i [Hin Hbi]]. apply in_seq in Hin.
    rewrite andb_true_iff in Hbi. exists i; intuition lia.
  - intros [i [Hi [HSi HPi]]]. exists i.
    split; [apply in_seq; lia | rewrite HSi, HPi; reflexivity].
Qed.

Lemma fair_or_unfair_sub : forall n isP S,
  is_fair_sub n isP S \/ is_unfair_sub n isP S.
Proof.
  intros n isP S.
  destruct (is_unfair_sub_b n isP S) eqn:Hu.
  - right. apply is_unfair_sub_b_spec; exact Hu.
  - left. intros i Hi HSi. destruct (isP i) eqn:HPi; [|reflexivity].
    exfalso.
    assert (Htrue : is_unfair_sub_b n isP S = true).
    { apply is_unfair_sub_b_spec. exists i; auto. }
    rewrite Htrue in Hu; discriminate.
Qed.

Definition weak_axp_b (n : nat) (F kappa : Inst -> bool) (x : Inst) (S : Sub) : bool :=
  forallb (fun y => implb (F y && agree_on_b n S x y) (Bool.eqb (kappa y) (kappa x))) (all_vecs n).

Lemma weak_axp_b_spec : forall n F kappa x S,
  ext_inst n F -> ext_inst n kappa ->
  (weak_axp_b n F kappa x S = true <-> WeakAXp n F kappa x S).
Proof.
  intros n F kappa x S HextF HextK.
  unfold weak_axp_b, WeakAXp. rewrite forallb_forall. split.
  - intros H y HFy Hag.
    destruct (all_vecs_complete n y) as [v [Hv Hvy]].
    specialize (H v Hv).
    assert (HFv : F v = true) by (rewrite (HextF v y Hvy); exact HFy).
    assert (Hagv : agree_on_b n S x v = true).
    { apply agree_on_b_spec. intros i Hi HSi. rewrite (Hvy i Hi). apply Hag; assumption. }
    rewrite HFv, Hagv in H. simpl in H.
    apply Bool.eqb_prop in H. rewrite <- (HextK v y Hvy); exact H.
  - intros H y Hy.
    destruct (F y) eqn:HFy; [|reflexivity].
    destruct (agree_on_b n S x y) eqn:Hagb; [|reflexivity].
    simpl. apply Bool.eqb_true_iff.
    apply H; [exact HFy | apply agree_on_b_spec; exact Hagb].
Qed.

Lemma weak_axp_ext_sub : forall n F kappa x S1 S2,
  sub_eq n S1 S2 -> WeakAXp n F kappa x S1 -> WeakAXp n F kappa x S2.
Proof.
  intros n F kappa x S1 S2 Heq HW y HFy Hag.
  apply HW; [exact HFy|]. intros i Hi HS1. apply Hag; [exact Hi | rewrite <- Heq; auto].
Qed.

Definition axp_b (n : nat) (F kappa : Inst -> bool) (x : Inst) (S : Sub) : bool :=
  weak_axp_b n F kappa x S &&
  forallb (fun T => implb (sub_lt_b n T S) (negb (weak_axp_b n F kappa x T))) (all_vecs n).

Lemma axp_b_spec : forall n F kappa x S,
  ext_inst n F -> ext_inst n kappa ->
  (axp_b n F kappa x S = true <-> AXp n F kappa x S).
Proof.
  intros n F kappa x S HextF HextK.
  unfold axp_b, AXp. rewrite andb_true_iff, weak_axp_b_spec, forallb_forall; auto.
  split.
  - intros [HW Hmin]. split; [exact HW|].
    intros T Hlt HWT.
    destruct (all_vecs_complete n T) as [V [HV HVT]].
    specialize (Hmin V HV).
    assert (HltV : sub_lt_b n V S = true).
    { apply sub_lt_b_spec. destruct Hlt as [Hle [i [Hi [HTi HSi]]]].
      split.
      - intros j Hj HVj. apply Hle; [exact Hj | rewrite <- (HVT j Hj); exact HVj].
      - exists i. rewrite (HVT i Hi); auto. }
    rewrite HltV in Hmin. simpl in Hmin. apply negb_true_iff in Hmin.
    assert (HWV : weak_axp_b n F kappa x V = true).
    { apply weak_axp_b_spec; auto. apply (weak_axp_ext_sub n F kappa x T V); auto.
      intros j Hj; symmetry; apply HVT; exact Hj. }
    rewrite HWV in Hmin; discriminate.
  - intros [HW Hmin]. split; [exact HW|].
    intros T HT. destruct (sub_lt_b n T S) eqn:Hlt; [|reflexivity].
    simpl. apply negb_true_iff.
    destruct (weak_axp_b n F kappa x T) eqn:HWT; [|reflexivity].
    exfalso. apply (Hmin T).
    + apply sub_lt_b_spec; exact Hlt.
    + apply weak_axp_b_spec; auto.
Qed.

Definition cov_le_b (n : nat) (F : Inst -> bool) (x : Inst) (A B : Sub) : bool :=
  forallb (fun y => implb (F y && agree_on_b n A x y) (agree_on_b n B x y)) (all_vecs n).

Lemma cov_le_b_spec : forall n F x A B,
  ext_inst n F ->
  (cov_le_b n F x A B = true <-> cov_le n F x A B).
Proof.
  intros n F x A B HextF. unfold cov_le_b, cov_le. rewrite forallb_forall. split.
  - intros H y HFy HagA.
    destruct (all_vecs_complete n y) as [v [Hv Hvy]].
    specialize (H v Hv).
    assert (HFv : F v = true) by (rewrite (HextF v y Hvy); exact HFy).
    assert (HagAv : agree_on_b n A x v = true).
    { apply agree_on_b_spec. intros i Hi HAi. rewrite (Hvy i Hi). apply HagA; auto. }
    rewrite HFv, HagAv in H. simpl in H. apply agree_on_b_spec in H.
    intros i Hi HBi. rewrite <- (Hvy i Hi). apply H; auto.
  - intros H y Hy.
    destruct (F y) eqn:HFy; [|reflexivity].
    destruct (agree_on_b n A x y) eqn:HagA; [|reflexivity].
    simpl. apply agree_on_b_spec. apply H; [exact HFy | apply agree_on_b_spec; exact HagA].
Qed.

Definition cov_lt_b (n : nat) (F : Inst -> bool) (x : Inst) (A B : Sub) : bool :=
  cov_le_b n F x A B &&
  existsb (fun y => F y && agree_on_b n B x y && negb (agree_on_b n A x y)) (all_vecs n).

Lemma cov_lt_b_spec : forall n F x A B,
  ext_inst n F ->
  (cov_lt_b n F x A B = true <-> cov_lt n F x A B).
Proof.
  intros n F x A B HextF. unfold cov_lt_b, cov_lt.
  rewrite andb_true_iff, cov_le_b_spec, existsb_exists; auto. split.
  - intros [Hle [y [Hy Hby]]].
    rewrite !andb_true_iff, negb_true_iff in Hby.
    destruct Hby as [[HFy HagB] HnA].
    split; [exact Hle|]. exists y. repeat split; [exact HFy | apply agree_on_b_spec; exact HagB|].
    intro HagA. apply agree_on_b_spec in HagA. rewrite HagA in HnA; discriminate.
  - intros [Hle [y [HFy [HagB HnA]]]].
    split; [exact Hle|].
    destruct (all_vecs_complete n y) as [v [Hv Hvy]].
    exists v. split; [exact Hv|].
    rewrite !andb_true_iff, negb_true_iff. repeat split.
    + rewrite (HextF v y Hvy); exact HFy.
    + apply agree_on_b_spec. intros i Hi HBi. rewrite (Hvy i Hi). apply HagB; auto.
    + destruct (agree_on_b n A x v) eqn:HA; [|reflexivity].
      exfalso. apply HnA. apply agree_on_b_spec in HA.
      intros i Hi HAi. rewrite <- (Hvy i Hi). apply HA; auto.
Qed.

Definition pi_exp_b (n : nat) (F kappa : Inst -> bool) (x : Inst) (S : Sub) : bool :=
  axp_b n F kappa x S &&
  forallb (fun T => implb (axp_b n F kappa x T) (negb (cov_lt_b n F x S T))) (all_vecs n).

Lemma pi_exp_b_spec : forall n F kappa x S,
  ext_inst n F -> ext_inst n kappa ->
  (pi_exp_b n F kappa x S = true <-> PI_exp n F kappa x S).
Proof.
  intros n F kappa x S HextF HextK.
  unfold pi_exp_b, PI_exp. rewrite andb_true_iff, axp_b_spec, forallb_forall; auto. split.
  - intros [Hax Hmax]. split; [exact Hax|].
    intros T HaxT Hclt.
    destruct (all_vecs_complete n T) as [V [HV HVT]].
    specialize (Hmax V HV).
    assert (HaxV : axp_b n F kappa x V = true).
    { apply axp_b_spec; auto. destruct HaxT as [HWT HminT]. split.
      - apply (weak_axp_ext_sub n F kappa x T V); auto. intros i Hi; symmetry; apply HVT; exact Hi.
      - intros U HltU. apply HminT. destruct HltU as [Hle [i [Hi [HUi HVi]]]].
        split.
        + intros j Hj HUj. rewrite <- (HVT j Hj). apply Hle; auto.
        + exists i. rewrite <- (HVT i Hi); auto. }
    rewrite HaxV in Hmax. simpl in Hmax. apply negb_true_iff in Hmax.
    assert (HcltV : cov_lt_b n F x S V = true).
    { apply cov_lt_b_spec; auto. destruct Hclt as [Hcle [y [HFy [HagT HnS]]]].
      split.
      - intros z HFz HagS i Hi HVi. rewrite (HVT i Hi) in HVi. apply Hcle; auto.
      - exists y. repeat split; auto. intros i Hi HVi. rewrite (HVT i Hi) in HVi. apply HagT; auto. }
    rewrite HcltV in Hmax; discriminate.
  - intros [Hax Hmax]. split; [exact Hax|].
    intros T HT. destruct (axp_b n F kappa x T) eqn:HaxT; [|reflexivity].
    simpl. apply negb_true_iff. destruct (cov_lt_b n F x S T) eqn:Hclt; [|reflexivity].
    exfalso. apply (Hmax T).
    + apply axp_b_spec; auto.
    + apply cov_lt_b_spec; auto.
Qed.

(* Constructive finite cardinality & maximization *)
Fixpoint card_sub (n : nat) (S : Sub) : nat :=
  match n with
  | 0 => 0
  | S m => (if S m then 1 else 0) + card_sub m S
  end.

Lemma card_sub_le : forall n A B, sub_le n A B -> card_sub n A <= card_sub n B.
Proof.
  induction n as [|m IH]; intros A B Hle; simpl; [lia|].
  assert (Hm : sub_le m A B) by (intros i Hi; apply Hle; lia).
  specialize (IH A B Hm).
  destruct (A m) eqn:HAm.
  - rewrite (Hle m (Nat.lt_succ_diag_r m) HAm). lia.
  - destruct (B m); lia.
Qed.

Lemma card_sub_lt : forall n A B, sub_lt n A B -> card_sub n A < card_sub n B.
Proof.
  induction n as [|m IH]; intros A B [Hle [i [Hi [HAi HBi]]]]; [lia|].
  simpl.
  assert (Hm : sub_le m A B) by (intros j Hj; apply Hle; lia).
  destruct (Nat.eq_dec i m) as [->|Hne].
  - rewrite HAi, HBi. pose proof (card_sub_le m A B Hm). lia.
  - assert (Hltm : sub_lt m A B) by (split; [exact Hm | exists i; intuition lia]).
    specialize (IH A B Hltm).
    destruct (A m) eqn:HAm.
    + rewrite (Hle m (Nat.lt_succ_diag_r m) HAm). lia.
    + destruct (B m); lia.
Qed.

Lemma forallb_false_exists : forall {A : Type} (p : A -> bool) (l : list A),
  forallb p l = false -> exists a, In a l /\ p a = false.
Proof.
  intros A p l. induction l as [|h t IH]; simpl; [discriminate|].
  destruct (p h) eqn:Hph; simpl; intro H.
  - destruct (IH H) as [a [Ha Hpa]]. exists a; auto.
  - exists h; auto.
Qed.

Lemma weak_axp_contains_axp : forall n F kappa x S,
  ext_inst n F -> ext_inst n kappa ->
  WeakAXp n F kappa x S ->
  exists A, AXp n F kappa x A /\ sub_le n A S.
Proof.
  intros n F kappa x S HextF HextK.
  remember (card_sub n S) as k eqn:Hk.
  revert S Hk.
  induction k as [k IH] using lt_wf_ind.
  intros S Hk HWS.
  destruct (axp_b n F kappa x S) eqn:Hax.
  - exists S. split; [apply axp_b_spec; auto | intros i Hi HSi; exact HSi].
  - unfold axp_b in Hax.
    assert (HWb : weak_axp_b n F kappa x S = true) by (apply weak_axp_b_spec; auto).
    rewrite HWb in Hax. simpl in Hax.
    apply forallb_false_exists in Hax.
    destruct Hax as [T [HT Hfail]].
    destruct (sub_lt_b n T S) eqn:Hltb; [|simpl in Hfail; discriminate].
    simpl in Hfail. apply negb_false_iff in Hfail.
    assert (Hlt : sub_lt n T S) by (apply sub_lt_b_spec; exact Hltb).
    assert (HWT : WeakAXp n F kappa x T) by (apply weak_axp_b_spec; auto).
    assert (Hcard : card_sub n T < k) by (rewrite Hk; apply card_sub_lt; exact Hlt).
    destruct (IH (card_sub n T) Hcard T eq_refl HWT) as [A [HaxA HleAT]].
    exists A. split; [exact HaxA|].
    intros i Hi HAi. apply (proj1 Hlt); [exact Hi | apply HleAT; auto].
Qed.

Definition cov_count (n : nat) (F : Inst -> bool) (x : Inst) (S : Sub) : nat :=
  length (filter (fun y => F y && agree_on_b n S x y) (all_vecs n)).

Lemma filter_length_le_if_imp : forall {A : Type} (p q : A -> bool) (l : list A),
  (forall a, In a l -> p a = true -> q a = true) ->
  length (filter p l) <= length (filter q l).
Proof.
  intros A p q l. induction l as [|h t IH]; intro H; simpl; [lia|].
  assert (Ht : length (filter p t) <= length (filter q t))
    by (apply IH; intros a Ha; apply H; right; exact Ha).
  destruct (p h) eqn:Hph.
  - rewrite (H h (or_introl eq_refl) Hph). simpl. lia.
  - destruct (q h); simpl; lia.
Qed.

Lemma filter_length_lt_if_strict : forall {A : Type} (p q : A -> bool) (l : list A) (w : A),
  (forall a, In a l -> p a = true -> q a = true) ->
  In w l -> q w = true -> p w = false ->
  length (filter p l) < length (filter q l).
Proof.
  intros A p q l. induction l as [|h t IH]; intros w Himp Hin Hqw Hpw; [inversion Hin|].
  simpl. destruct Hin as [->|Hin].
  - rewrite Hpw, Hqw. simpl.
    pose proof (filter_length_le_if_imp p q t (fun a Ha => Himp a (or_intror Ha))). lia.
  - assert (Hlt : length (filter p t) < length (filter q t))
      by (apply (IH w); auto; intros a Ha; apply Himp; right; exact Ha).
    destruct (p h) eqn:Hph.
    + rewrite (Himp h (or_introl eq_refl) Hph). simpl. lia.
    + destruct (q h); simpl; lia.
Qed.

Lemma cov_count_le_max : forall n F x S, cov_count n F x S <= length (all_vecs n).
Proof.
  intros n F x S. unfold cov_count.
  induction (all_vecs n) as [|h t IH]; simpl; [lia|].
  destruct (F h && agree_on_b n S x h); simpl; lia.
Qed.

Lemma cov_count_lt : forall n F x A B,
  ext_inst n F -> cov_lt n F x A B -> cov_count n F x A < cov_count n F x B.
Proof.
  intros n F x A B HextF [Hle [y [HFy [HagB HnA]]]].
  destruct (all_vecs_complete n y) as [v [Hv Hvy]].
  unfold cov_count.
  apply (filter_length_lt_if_strict _ _ _ v).
  - intros a _ Ha. rewrite andb_true_iff in Ha |- *. destruct Ha as [HFa HagAa].
    split; [exact HFa | apply agree_on_b_spec; apply Hle; [exact HFa | apply agree_on_b_spec; exact HagAa]].
  - exact Hv.
  - rewrite andb_true_iff. split.
    + rewrite (HextF v y Hvy); exact HFy.
    + apply agree_on_b_spec. intros i Hi HBi. rewrite (Hvy i Hi). apply HagB; auto.
  - destruct (F v && agree_on_b n A x v) eqn:HvA; [|reflexivity].
    rewrite andb_true_iff in HvA. destruct HvA as [_ HagAv].
    exfalso. apply HnA. apply agree_on_b_spec in HagAv.
    intros i Hi HAi. rewrite <- (Hvy i Hi). apply HagAv; auto.
Qed.

Lemma cov_le_trans : forall n F x A B C,
  cov_le n F x A B -> cov_le n F x B C -> cov_le n F x A C.
Proof.
  intros n F x A B C HAB HBC y HFy HagA. apply HBC; [exact HFy | apply HAB; auto].
Qed.

Lemma sub_le_implies_cov_le : forall n F x A B,
  sub_le n A B -> cov_le n F x B A.
Proof.
  intros n F x A B Hle y _ HagB i Hi HAi. apply HagB; [exact Hi | apply Hle; auto].
Qed.

Lemma axp_subsumed_by_pi : forall n F kappa x A,
  ext_inst n F -> ext_inst n kappa ->
  AXp n F kappa x A ->
  exists T, PI_exp n F kappa x T /\ cov_le n F x A T.
Proof.
  intros n F kappa x A HextF HextK.
  remember (length (all_vecs n) - cov_count n F x A) as d eqn:Hd.
  revert A Hd.
  induction d as [d IH] using lt_wf_ind.
  intros A Hd HaxA.
  destruct (pi_exp_b n F kappa x A) eqn:Hpi.
  - exists A. split; [apply pi_exp_b_spec; auto | intros y _ H; exact H].
  - unfold pi_exp_b in Hpi.
    assert (Haxb : axp_b n F kappa x A = true) by (apply axp_b_spec; auto).
    rewrite Haxb in Hpi. simpl in Hpi.
    apply forallb_false_exists in Hpi.
    destruct Hpi as [B [HB Hfail]].
    destruct (axp_b n F kappa x B) eqn:HaxB; [|simpl in Hfail; discriminate].
    simpl in Hfail. apply negb_false_iff in Hfail.
    assert (Hclt : cov_lt n F x A B) by (apply cov_lt_b_spec; auto).
    assert (HaxBp : AXp n F kappa x B) by (apply axp_b_spec; auto).
    assert (Hcc : cov_count n F x A < cov_count n F x B) by (apply cov_count_lt; auto).
    pose proof (cov_count_le_max n F x B) as HmaxB.
    assert (Hd' : length (all_vecs n) - cov_count n F x B < d) by lia.
    destruct (IH (length (all_vecs n) - cov_count n F x B) Hd' B eq_refl HaxBp) as [T [HpiT HcleBT]].
    exists T. split; [exact HpiT | apply (cov_le_trans n F x A B T (proj1 Hclt) HcleBT)].
Qed.

Lemma weak_axp_subsumed_by_pi : forall n F kappa x S,
  ext_inst n F -> ext_inst n kappa ->
  WeakAXp n F kappa x S ->
  exists T, PI_exp n F kappa x T /\ cov_le n F x S T.
Proof.
  intros n F kappa x S HextF HextK HWS.
  destruct (weak_axp_contains_axp n F kappa x S HextF HextK HWS) as [A [HaxA HleAS]].
  destruct (axp_subsumed_by_pi n F kappa x A HextF HextK HaxA) as [T [HpiT HcleAT]].
  exists T. split; [exact HpiT|].
  apply (cov_le_trans n F x S A T); [apply sub_le_implies_cov_le; exact HleAS | exact HcleAT].
Qed.

(* PI is coverage-maximal among ALL WeakAXps, not just AXps *)
Lemma pi_maximal_over_weak_axp : forall n F kappa x T W,
  ext_inst n F -> ext_inst n kappa ->
  PI_exp n F kappa x T ->
  WeakAXp n F kappa x W ->
  cov_le n F x T W ->
  cov_le n F x W T.
Proof.
  intros n F kappa x T W HextF HextK [HaxT HmaxT] HWW HcleTW.
  destruct (weak_axp_contains_axp n F kappa x W HextF HextK HWW) as [A [HaxA HleAW]].
  assert (HcleTA : cov_le n F x T A).
  { apply (cov_le_trans n F x T W A HcleTW (sub_le_implies_cov_le n F x A W HleAW)). }
  intros y HFy HagW.
  destruct (agree_on_b n T x y) eqn:HagT; [apply agree_on_b_spec; exact HagT|].
  exfalso. apply (HmaxT A HaxA).
  split; [exact HcleTA|].
  exists y. repeat split; [exact HFy | apply (sub_le_implies_cov_le n F x A W HleAW y HFy HagW)|].
  intro Hc. apply agree_on_b_spec in Hc. rewrite Hc in HagT; discriminate.
Qed.

(* Helper: extensionality of conj_space *)
Lemma ext_conj_space : forall n F C,
  ext_inst n F -> ext_inst n C -> ext_inst n (conj_space F C).
Proof.
  intros n F C HF HC x y Hag. unfold conj_space.
  rewrite (HF x y Hag), (HC x y Hag). reflexivity.
Qed.

Lemma ext_of_depends_on : forall n mask C,
  depends_on n mask C -> ext_inst n C.
Proof.
  intros n mask C Hdep x y Hag. apply Hdep. intros i Hi _. apply Hag; exact Hi.
Qed.

(* Helper: weak AXp monotonicity under subspace *)
Lemma weak_axp_subspace : forall n F C kappa x S,
  WeakAXp n F kappa x S -> WeakAXp n (conj_space F C) kappa x S.
Proof.
  intros n F C kappa x S HW y Hy Hag.
  unfold conj_space in Hy. rewrite andb_true_iff in Hy.
  apply HW; [exact (proj1 Hy) | exact Hag].
Qed.

(* Helper: FTU monotonicity under subspace *)
Lemma ftu_subspace : forall n isP F C kappa,
  ConstrainedFTU n isP F kappa -> ConstrainedFTU n isP (conj_space F C) kappa.
Proof.
  intros n isP F C kappa Hftu x y Hx Hy Hag.
  unfold conj_space in Hx, Hy. rewrite andb_true_iff in Hx, Hy.
  apply Hftu; [exact (proj1 Hx) | exact (proj1 Hy) | exact Hag].
Qed.

(* ========================================================================= *)
(* Section 2: No-Cross Product Space Equivalence (FTU <-> Exist <-> Univ)    *)
(* ========================================================================= *)

Lemma nocross_fair_cov_implies_fair_axp : forall n isP F kappa x A T,
  product_split n isP F ->
  F x = true ->
  is_fair_sub n isP A ->
  AXp n F kappa x T ->
  cov_le n F x A T ->
  is_fair_sub n isP T.
Proof.
  intros n isP F kappa x A T Hprod HFx HfairA [HWT HminT] HcleAT.
  intros i Hi HTi. destruct (isP i) eqn:HPi; [|reflexivity].
  exfalso.
  set (Tn := sub_diff T isP).
  assert (Hlt : sub_lt n Tn T).
  { split.
    - intros j Hj Hjn. unfold Tn, sub_diff in Hjn. rewrite andb_true_iff in Hjn; exact (proj1 Hjn).
    - exists i. repeat split; [exact Hi | unfold Tn, sub_diff; rewrite HTi, HPi; reflexivity | exact HTi]. }
  apply (HminT Tn Hlt).
  intros y HFy HagTn.
  apply HWT; [exact HFy|].
  intros j Hj HTj.
  destruct (isP j) eqn:HPj.
  - (* Show y agrees with x on protected feature j via splice *)
    set (z := splice isP y x).
    assert (HFz : F z = true) by (apply Hprod; assumption).
    assert (HagAz : agree_on n A x z).
    { intros k Hk HAk. unfold z, splice. rewrite (HfairA k Hk HAk). reflexivity. }
    specialize (HcleAT z HFz HagAz j Hj HTj).
    unfold z, splice in HcleAT. rewrite HPj in HcleAT. exact HcleAT.
  - apply HagTn; [exact Hj | unfold Tn, sub_diff; rewrite HTj, HPj; reflexivity].
Qed.

Theorem nocross_ftu_iff_univ : forall n isP F kappa,
  ext_inst n F -> ext_inst n kappa ->
  product_split n isP F ->
  (ConstrainedFTU n isP F kappa <-> UnivFair n isP F kappa).
Proof.
  intros n isP F kappa HextF HextK Hprod. split.
  - intro Hftu. split; [exact Hftu|].
    intros x HFx [T [[[HWT HminT] _] [i [Hi [HTi HPi]]]]].
    set (Tn := sub_diff T isP).
    assert (Hlt : sub_lt n Tn T).
    { split.
      - intros j Hj Hjn. unfold Tn, sub_diff in Hjn. rewrite andb_true_iff in Hjn; exact (proj1 Hjn).
      - exists i. repeat split; [exact Hi | unfold Tn, sub_diff; rewrite HTi, HPi; reflexivity | exact HTi]. }
    apply (HminT Tn Hlt).
    intros y HFy HagTn.
    set (z := splice isP x y).
    assert (HFz : F z = true) by (apply Hprod; assumption).
    assert (Hyz : kappa y = kappa z).
    { apply Hftu; [exact HFy | exact HFz|].
      intros j Hj HPj. unfold z, splice. rewrite HPj. reflexivity. }
    rewrite Hyz. apply HWT; [exact HFz|].
    intros j Hj HTj. unfold z, splice. destruct (isP j) eqn:HPj; [reflexivity|].
    apply HagTn; [exact Hj | unfold Tn, sub_diff; rewrite HTj, HPj; reflexivity].
  - intros [Hftu _]. exact Hftu.
Qed.

Theorem nocross_ftu_iff_exist : forall n isP F kappa,
  ext_inst n F -> ext_inst n kappa ->
  product_split n isP F ->
  (ConstrainedFTU n isP F kappa <-> ExistFair n isP F kappa).
Proof.
  intros n isP F kappa HextF HextK Hprod. split.
  - intro Hftu. split; [exact Hftu|].
    intros x HFx.
    set (Nsub := fun i => negb (isP i)).
    assert (HWN : WeakAXp n F kappa x Nsub).
    { intros y HFy Hag. apply Hftu; [exact HFy | exact HFx|].
      intros i Hi HPi. symmetry. apply Hag; [exact Hi | unfold Nsub; rewrite HPi; reflexivity]. }
    destruct (weak_axp_subsumed_by_pi n F kappa x Nsub HextF HextK HWN) as [T [HpiT HcleNT]].
    exists T. split; [exact HpiT|].
    apply (nocross_fair_cov_implies_fair_axp n isP F kappa x Nsub T Hprod HFx); [| exact (proj1 HpiT) | exact HcleNT].
    intros i Hi HNi. unfold Nsub in HNi. apply negb_true_iff in HNi; exact HNi.
  - intros [Hftu _]. exact Hftu.
Qed.

(* ========================================================================= *)
(* Section 3: Regime A1 — No-Cross C1, Relaxing Pure-P Constraint C2         *)
(* ========================================================================= *)

Lemma product_split_conj_mask : forall n mask F C,
  product_split n mask F -> depends_on n mask C ->
  product_split n mask (conj_space F C).
Proof.
  intros n mask F C Hprod Hdep x y Hx Hy.
  unfold conj_space in *. rewrite andb_true_iff in Hx, Hy |- *.
  split; [apply Hprod; [exact (proj1 Hx) | exact (proj1 Hy)]|].
  rewrite <- (proj2 Hx). apply Hdep. intros i Hi Hm. unfold splice. rewrite Hm. reflexivity.
Qed.

Theorem a1_fair_down : forall n isP F1 C2 kappa x,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 ->
  depends_on n isP C2 ->
  conj_space F1 C2 x = true ->
  HasFairPI n isP F1 kappa x ->
  HasFairPI n isP (conj_space F1 C2) kappa x.
Proof.
  intros n isP F1 C2 kappa x HextF1 HextK Hprod1 Hdep2 HF12x [S [[[HWS _] _] HfairS]].
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n isP C2 Hdep2)]).
  assert (Hprod12 : product_split n isP (conj_space F1 C2))
    by (apply product_split_conj_mask; assumption).
  assert (HWS12 : WeakAXp n (conj_space F1 C2) kappa x S) by (apply weak_axp_subspace; exact HWS).
  destruct (weak_axp_subsumed_by_pi n (conj_space F1 C2) kappa x S Hext12 HextK HWS12) as [T [HpiT HcleST]].
  exists T. split; [exact HpiT|].
  apply (nocross_fair_cov_implies_fair_axp n isP (conj_space F1 C2) kappa x S T Hprod12 HF12x HfairS (proj1 HpiT) HcleST).
Qed.

Theorem a1_unfair_up : forall n isP F1 C2 kappa x,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 ->
  depends_on n isP C2 ->
  conj_space F1 C2 x = true ->
  HasUnfairPI n isP (conj_space F1 C2) kappa x ->
  HasUnfairPI n isP F1 kappa x.
Proof.
  intros n isP F1 C2 kappa x HextF1 HextK Hprod1 Hdep2 HF12x [T [HpiT [p0 [Hp0 [HTp0 HPp0]]]]].
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n isP C2 Hdep2)]).
  assert (Hprod12 : product_split n isP (conj_space F1 C2))
    by (apply product_split_conj_mask; assumption).
  assert (HF1x : F1 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x)).
  assert (HC2x : C2 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj2 HF12x)).
  (* Lift T to T' = T \/ isP in F1 *)
  set (T' := sub_union T isP).
  assert (HWT' : WeakAXp n F1 kappa x T').
  { intros y HF1y HagT'.
    assert (HC2y : C2 y = true).
    { rewrite <- HC2x. apply Hdep2. intros i Hi HPi. symmetry. apply HagT'; [exact Hi | unfold T', sub_union; rewrite HPi, orb_true_r; reflexivity]. }
    apply (proj1 (proj1 HpiT)); [unfold conj_space; rewrite HF1y, HC2y; reflexivity|].
    intros i Hi HTi. apply HagT'; [exact Hi | unfold T', sub_union; rewrite HTi; reflexivity]. }
  destruct (weak_axp_subsumed_by_pi n F1 kappa x T' HextF1 HextK HWT') as [S [HpiS HcleT'S]].
  destruct (fair_or_unfair_sub n isP S) as [HfairS | HunfairS].
  - exfalso.
    (* S is fair in F1, so S covers T in F12 *)
    assert (HWS12 : WeakAXp n (conj_space F1 C2) kappa x S)
      by (apply weak_axp_subspace; exact (proj1 (proj1 HpiS))).
    assert (HcleTS12 : cov_le n (conj_space F1 C2) x T S).
    { intros y HF12y HagT.
      unfold conj_space in HF12y; rewrite andb_true_iff in HF12y.
      set (z := splice isP x y).
      assert (HF1z : F1 z = true) by (apply Hprod1; [exact HF1x | exact (proj1 HF12y)]).
      assert (HagT'z : agree_on n T' x z).
      { intros i Hi HT'i. unfold z, splice. destruct (isP i) eqn:HPi; [reflexivity|].
        unfold T', sub_union in HT'i. rewrite HPi, orb_false_r in HT'i. apply HagT; assumption. }
      specialize (HcleT'S z HF1z HagT'z).
      intros i Hi HSi. specialize (HcleT'S i Hi HSi).
      unfold z, splice in HcleT'S. rewrite (HfairS i Hi HSi) in HcleT'S. exact HcleT'S. }
    (* By PI maximality of T in F12, cov_le S T in F12 *)
    assert (HcleST12 : cov_le n (conj_space F1 C2) x S T)
      by (apply (pi_maximal_over_weak_axp n (conj_space F1 C2) kappa x T S Hext12 HextK HpiT HWS12 HcleTS12)).
    (* Hence T must be fair by nocross_fair_cov_implies_fair_axp, contradicting p0 in T *)
    pose proof (nocross_fair_cov_implies_fair_axp n isP (conj_space F1 C2) kappa x S T Hprod12 HF12x HfairS (proj1 HpiT) HcleST12) as HfairT.
    rewrite (HfairT p0 Hp0 HTp0) in HPp0; discriminate.
  - exists S. split; assumption.
Qed.

Theorem a1_exist_down : forall n isP F1 C2 kappa,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 -> depends_on n isP C2 ->
  ExistFair n isP F1 kappa -> ExistFair n isP (conj_space F1 C2) kappa.
Proof.
  intros n isP F1 C2 kappa HextF1 HextK Hprod1 Hdep2 [Hftu Hex].
  split; [apply ftu_subspace; exact Hftu|].
  intros x HF12x. apply (a1_fair_down n isP F1 C2 kappa x); auto.
  apply Hex. unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x).
Qed.

Theorem a1_univ_down : forall n isP F1 C2 kappa,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 -> depends_on n isP C2 ->
  UnivFair n isP F1 kappa -> UnivFair n isP (conj_space F1 C2) kappa.
Proof.
  intros n isP F1 C2 kappa HextF1 HextK Hprod1 Hdep2 [Hftu Hun].
  split; [apply ftu_subspace; exact Hftu|].
  intros x HF12x Hun12.
  apply (Hun x).
  - unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x).
  - apply (a1_unfair_up n isP F1 C2 kappa x); auto.
Qed.

(* ========================================================================= *)
(* Section 4: Regime A2 — No-Cross C1, Relaxing Pure-N Constraint C2         *)
(* ========================================================================= *)

Lemma product_split_conj_neg_mask : forall n mask F C,
  product_split n mask F -> depends_on n (fun i => negb (mask i)) C ->
  product_split n mask (conj_space F C).
Proof.
  intros n mask F C Hprod Hdep x y Hx Hy.
  unfold conj_space in *. rewrite andb_true_iff in Hx, Hy |- *.
  split; [apply Hprod; [exact (proj1 Hx) | exact (proj1 Hy)]|].
  rewrite <- (proj2 Hy). apply Hdep. intros i Hi Hnm.
  apply negb_true_iff in Hnm. unfold splice. rewrite Hnm. reflexivity.
Qed.

Theorem a2_fair_down : forall n isP F1 C2 kappa x,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 ->
  depends_on n (fun i => negb (isP i)) C2 ->
  conj_space F1 C2 x = true ->
  HasFairPI n isP F1 kappa x ->
  HasFairPI n isP (conj_space F1 C2) kappa x.
Proof.
  intros n isP F1 C2 kappa x HextF1 HextK Hprod1 Hdep2 HF12x [S [[[HWS _] _] HfairS]].
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n _ C2 Hdep2)]).
  assert (Hprod12 : product_split n isP (conj_space F1 C2))
    by (apply product_split_conj_neg_mask; assumption).
  assert (HWS12 : WeakAXp n (conj_space F1 C2) kappa x S) by (apply weak_axp_subspace; exact HWS).
  destruct (weak_axp_subsumed_by_pi n (conj_space F1 C2) kappa x S Hext12 HextK HWS12) as [T [HpiT HcleST]].
  exists T. split; [exact HpiT|].
  apply (nocross_fair_cov_implies_fair_axp n isP (conj_space F1 C2) kappa x S T Hprod12 HF12x HfairS (proj1 HpiT) HcleST).
Qed.

Theorem a2_fair_up : forall n isP F1 C2 kappa x,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 ->
  depends_on n (fun i => negb (isP i)) C2 ->
  conj_space F1 C2 x = true ->
  HasFairPI n isP (conj_space F1 C2) kappa x ->
  HasFairPI n isP F1 kappa x.
Proof.
  intros n isP F1 C2 kappa x HextF1 HextK Hprod1 Hdep2 HF12x [S [[[HWS12 _] _] HfairS]].
  assert (HF1x : F1 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x)).
  assert (HC2x : C2 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj2 HF12x)).
  set (Nsub := fun i => negb (isP i)).
  assert (HWN1 : WeakAXp n F1 kappa x Nsub).
  { intros y HF1y HagN.
    assert (HC2y : C2 y = true).
    { rewrite <- HC2x. apply Hdep2. intros i Hi Hni. symmetry. apply HagN; assumption. }
    apply HWS12; [unfold conj_space; rewrite HF1y, HC2y; reflexivity|].
    intros i Hi HSi. apply HagN; [exact Hi | unfold Nsub; rewrite (HfairS i Hi HSi); reflexivity]. }
  destruct (weak_axp_subsumed_by_pi n F1 kappa x Nsub HextF1 HextK HWN1) as [T [HpiT HcleNT]].
  exists T. split; [exact HpiT|].
  apply (nocross_fair_cov_implies_fair_axp n isP F1 kappa x Nsub T Hprod1 HF1x); [| exact (proj1 HpiT) | exact HcleNT].
  intros i Hi HNi. unfold Nsub in HNi. apply negb_true_iff in HNi; exact HNi.
Qed.

Theorem a2_exist_down : forall n isP F1 C2 kappa,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 -> depends_on n (fun i => negb (isP i)) C2 ->
  ExistFair n isP F1 kappa -> ExistFair n isP (conj_space F1 C2) kappa.
Proof.
  intros n isP F1 C2 kappa HextF1 HextK Hprod1 Hdep2 Hex1.
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n _ C2 Hdep2)]).
  assert (Hprod12 : product_split n isP (conj_space F1 C2))
    by (apply product_split_conj_neg_mask; assumption).
  apply (nocross_ftu_iff_exist n isP _ kappa Hext12 HextK Hprod12).
  apply ftu_subspace. exact (proj1 Hex1).
Qed.

Theorem a2_univ_down : forall n isP F1 C2 kappa,
  ext_inst n F1 -> ext_inst n kappa ->
  product_split n isP F1 -> depends_on n (fun i => negb (isP i)) C2 ->
  UnivFair n isP F1 kappa -> UnivFair n isP (conj_space F1 C2) kappa.
Proof.
  intros n isP F1 C2 kappa HextF1 HextK Hprod1 Hdep2 Hun1.
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n _ C2 Hdep2)]).
  assert (Hprod12 : product_split n isP (conj_space F1 C2))
    by (apply product_split_conj_neg_mask; assumption).
  apply (nocross_ftu_iff_univ n isP _ kappa Hext12 HextK Hprod12).
  apply ftu_subspace. exact (proj1 Hun1).
Qed.

(* ========================================================================= *)
(* Section 5: Regime D — Safe Component Pruning (Exact Invariance)           *)
(*   Component K (indicated by mask) is product-split in F1, C2 depends only *)
(*   on K, kappa is independent of K on F1, and F12 is non-empty on K.       *)
(* ========================================================================= *)

Section ComponentPruning.

Variable n : nat.
Variable isP : nat -> bool.
Variable mask : nat -> bool.
Variable F1 C2 kappa : Inst -> bool.

Hypothesis HextF1 : ext_inst n F1.
Hypothesis HextK  : ext_inst n kappa.
Hypothesis Hprod1 : product_split n mask F1.
Hypothesis Hdep2  : depends_on n mask C2.
Hypothesis Hindep : indep_on n mask F1 kappa.
(* Witness z0 in F1 & C2 ensures the K-slice of F12 is non-empty *)
Hypothesis Hnonempty : exists z0, conj_space F1 C2 z0 = true.

Let F12 := conj_space F1 C2.

Lemma comp_ext12 : ext_inst n F12.
Proof.
  apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n mask C2 Hdep2)].
Qed.

Lemma comp_prod12 : product_split n mask F12.
Proof.
  apply product_split_conj_mask; assumption.
Qed.

(* Any point x in F1 can be paired with z0 on mask to land in F12 *)
Lemma comp_partner_in_F12 : forall x, F1 x = true ->
  exists x', F12 x' = true /\ (forall i, i < n -> mask i = false -> x' i = x i) /\ kappa x' = kappa x.
Proof.
  intros x HF1x. destruct Hnonempty as [z0 HF12z0].
  unfold conj_space in HF12z0; rewrite andb_true_iff in HF12z0.
  set (x' := splice mask z0 x).
  exists x'. repeat split.
  - unfold F12, conj_space. rewrite andb_true_iff. split.
    + apply Hprod1; [exact (proj1 HF12z0) | exact HF1x].
    + rewrite <- (proj2 HF12z0). apply Hdep2. intros i Hi Hm. unfold x', splice. rewrite Hm. reflexivity.
  - intros i Hi Hm. unfold x', splice. rewrite Hm. reflexivity.
  - apply Hindep.
    + apply Hprod1; [exact (proj1 HF12z0) | exact HF1x].
    + exact HF1x.
    + intros i Hi Hm. unfold x', splice. rewrite Hm. reflexivity.
Qed.

(* No AXp in F1 or F12 can contain any variable in mask *)
Lemma comp_axp_disjoint_F1 : forall x S,
  F1 x = true -> AXp n F1 kappa x S -> forall i, i < n -> S i = true -> mask i = false.
Proof.
  intros x S HF1x [HWS HminS] i Hi HSi. destruct (mask i) eqn:Hmi; [|reflexivity].
  exfalso.
  set (S' := sub_diff S mask).
  assert (Hlt : sub_lt n S' S).
  { split.
    - intros j Hj HS'j. unfold S', sub_diff in HS'j. rewrite andb_true_iff in HS'j; exact (proj1 HS'j).
    - exists i. repeat split; [exact Hi | unfold S', sub_diff; rewrite HSi, Hmi; reflexivity | exact HSi]. }
  apply (HminS S' Hlt).
  intros y HF1y HagS'.
  set (w := splice mask x y).
  assert (HF1w : F1 w = true) by (apply Hprod1; assumption).
  rewrite (Hindep y w HF1y HF1w).
  - apply HWS; [exact HF1w|]. intros j Hj HSj. unfold w, splice.
    destruct (mask j) eqn:Hmj; [reflexivity | apply HagS'; [exact Hj | unfold S', sub_diff; rewrite HSj, Hmj; reflexivity]].
  - intros j Hj Hmj. unfold w, splice. rewrite Hmj. reflexivity.
Qed.

Lemma comp_axp_disjoint_F12 : forall x S,
  F12 x = true -> AXp n F12 kappa x S -> forall i, i < n -> S i = true -> mask i = false.
Proof.
  intros x S HF12x [HWS HminS] i Hi HSi. destruct (mask i) eqn:Hmi; [|reflexivity].
  exfalso.
  set (S' := sub_diff S mask).
  assert (Hlt : sub_lt n S' S).
  { split.
    - intros j Hj HS'j. unfold S', sub_diff in HS'j. rewrite andb_true_iff in HS'j; exact (proj1 HS'j).
    - exists i. repeat split; [exact Hi | unfold S', sub_diff; rewrite HSi, Hmi; reflexivity | exact HSi]. }
  apply (HminS S' Hlt).
  intros y HF12y HagS'.
  set (w := splice mask x y).
  assert (HF12w : F12 w = true) by (apply comp_prod12; assumption).
  unfold F12, conj_space in HF12y, HF12w; rewrite andb_true_iff in HF12y, HF12w.
  rewrite (Hindep y w (proj1 HF12y) (proj1 HF12w)).
  - apply HWS; [unfold F12, conj_space; rewrite (proj1 HF12w), (proj2 HF12w); reflexivity|].
    intros j Hj HSj. unfold w, splice.
    destruct (mask j) eqn:Hmj; [reflexivity | apply HagS'; [exact Hj | unfold S', sub_diff; rewrite HSj, Hmj; reflexivity]].
  - intros j Hj Hmj. unfold w, splice. rewrite Hmj. reflexivity.
Qed.

(* For subsets disjoint from mask, WeakAXp, AXp, cov_le, and PI_exp match identically
   between (F1, x) and (F12, x') whenever x and x' agree outside mask! *)
Lemma comp_weak_axp_iff : forall x x' S,
  F1 x = true -> F12 x' = true ->
  (forall i, i < n -> mask i = false -> x' i = x i) ->
  (forall i, i < n -> S i = true -> mask i = false) ->
  (WeakAXp n F1 kappa x S <-> WeakAXp n F12 kappa x' S).
Proof.
  intros x x' S HF1x HF12x' Hagx Hdisj.
  assert (HF1x' : F1 x' = true) by (unfold F12, conj_space in HF12x'; rewrite andb_true_iff in HF12x'; exact (proj1 HF12x')).
  assert (Hkx : kappa x' = kappa x) by (apply Hindep; assumption).
  split.
  - intros HW1 y HF12y HagS.
    unfold F12, conj_space in HF12y; rewrite andb_true_iff in HF12y.
    rewrite Hkx. apply HW1; [exact (proj1 HF12y)|].
    intros i Hi HSi. rewrite <- (Hagx i Hi (Hdisj i Hi HSi)). apply HagS; assumption.
  - intros HW12 y HF1y HagS.
    destruct (comp_partner_in_F12 y HF1y) as [y' [HF12y' [Hagy Hky]]].
    rewrite <- Hky, <- Hkx. apply HW12; [exact HF12y'|].
    intros i Hi HSi.
    rewrite (Hagx i Hi (Hdisj i Hi HSi)), (Hagy i Hi (Hdisj i Hi HSi)).
    apply HagS; assumption.
Qed.

Lemma comp_axp_iff : forall x x' S,
  F1 x = true -> F12 x' = true ->
  (forall i, i < n -> mask i = false -> x' i = x i) ->
  (AXp n F1 kappa x S <-> AXp n F12 kappa x' S).
Proof.
  intros x x' S HF1x HF12x' Hagx. split.
  - intro Hax1.
    pose proof (comp_axp_disjoint_F1 x S HF1x Hax1) as HdisjS.
    split.
    + apply (comp_weak_axp_iff x x' S HF1x HF12x' Hagx HdisjS). exact (proj1 Hax1).
    + intros T Hlt HWT12.
      assert (HdisjT : forall i, i < n -> T i = true -> mask i = false)
        by (intros i Hi HTi; apply HdisjS; [exact Hi | apply (proj1 Hlt); auto]).
      apply (proj2 Hax1 T Hlt).
      apply (comp_weak_axp_iff x x' T HF1x HF12x' Hagx HdisjT). exact HWT12.
  - intro Hax12.
    pose proof (comp_axp_disjoint_F12 x' S HF12x' Hax12) as HdisjS.
    split.
    + apply (comp_weak_axp_iff x x' S HF1x HF12x' Hagx HdisjS). exact (proj1 Hax12).
    + intros T Hlt HWT1.
      assert (HdisjT : forall i, i < n -> T i = true -> mask i = false)
        by (intros i Hi HTi; apply HdisjS; [exact Hi | apply (proj1 Hlt); auto]).
      apply (proj2 Hax12 T Hlt).
      apply (comp_weak_axp_iff x x' T HF1x HF12x' Hagx HdisjT). exact HWT1.
Qed.

Lemma comp_cov_le_iff : forall x x' A B,
  F1 x = true -> F12 x' = true ->
  (forall i, i < n -> mask i = false -> x' i = x i) ->
  (forall i, i < n -> A i = true -> mask i = false) ->
  (forall i, i < n -> B i = true -> mask i = false) ->
  (cov_le n F1 x A B <-> cov_le n F12 x' A B).
Proof.
  intros x x' A B HF1x HF12x' Hagx HdisjA HdisjB. split.
  - intros Hle1 y HF12y HagA i Hi HBi.
    unfold F12, conj_space in HF12y; rewrite andb_true_iff in HF12y.
    rewrite (Hagx i Hi (HdisjB i Hi HBi)).
    apply (Hle1 y (proj1 HF12y)); [|exact Hi | exact HBi].
    intros j Hj HAj. rewrite <- (Hagx j Hj (HdisjA j Hj HAj)). apply HagA; assumption.
  - intros Hle12 y HF1y HagA i Hi HBi.
    destruct (comp_partner_in_F12 y HF1y) as [y' [HF12y' [Hagy _]]].
    rewrite <- (Hagx i Hi (HdisjB i Hi HBi)), <- (Hagy i Hi (HdisjB i Hi HBi)).
    apply (Hle12 y' HF12y'); [|exact Hi | exact HBi].
    intros j Hj HAj. rewrite (Hagx j Hj (HdisjA j Hj HAj)), (Hagy j Hj (HdisjA j Hj HAj)).
    apply HagA; assumption.
Qed.

Lemma comp_cov_lt_iff : forall x x' A B,
  F1 x = true -> F12 x' = true ->
  (forall i, i < n -> mask i = false -> x' i = x i) ->
  (forall i, i < n -> A i = true -> mask i = false) ->
  (forall i, i < n -> B i = true -> mask i = false) ->
  (cov_lt n F1 x A B <-> cov_lt n F12 x' A B).
Proof.
  intros x x' A B HF1x HF12x' Hagx HdisjA HdisjB. unfold cov_lt.
  rewrite (comp_cov_le_iff x x' A B HF1x HF12x' Hagx HdisjA HdisjB).
  split; intros [Hle [y [HFy [HagB HnA]]]]; split; try exact Hle.
  - destruct (comp_partner_in_F12 y HFy) as [y' [HF12y' [Hagy _]]].
    exists y'. repeat split; [exact HF12y'| |].
    + intros i Hi HBi. rewrite (Hagx i Hi (HdisjB i Hi HBi)), (Hagy i Hi (HdisjB i Hi HBi)). apply HagB; auto.
    + intro HagA'. apply HnA. intros i Hi HAi.
      rewrite <- (Hagx i Hi (HdisjA i Hi HAi)), <- (Hagy i Hi (HdisjA i Hi HAi)). apply HagA'; auto.
  - unfold F12, conj_space in HFy; rewrite andb_true_iff in HFy.
    exists y. repeat split; [exact (proj1 HFy)| |].
    + intros i Hi HBi. rewrite <- (Hagx i Hi (HdisjB i Hi HBi)). apply HagB; auto.
    + intro HagA. apply HnA. intros i Hi HAi.
      rewrite (Hagx i Hi (HdisjA i Hi HAi)). apply HagA; auto.
Qed.

Theorem d_component_exact_pi_invariance : forall x x' S,
  F1 x = true -> F12 x' = true ->
  (forall i, i < n -> mask i = false -> x' i = x i) ->
  (PI_exp n F1 kappa x S <-> PI_exp n F12 kappa x' S).
Proof.
  intros x x' S HF1x HF12x' Hagx. unfold PI_exp.
  split; intros [Hax Hmax].
  - pose proof (comp_axp_disjoint_F1 x S HF1x Hax) as HdisjS.
    split; [apply (comp_axp_iff x x' S HF1x HF12x' Hagx); exact Hax|].
    intros T HaxT12 Hclt12.
    pose proof (comp_axp_disjoint_F12 x' T HF12x' HaxT12) as HdisjT.
    apply (Hmax T); [apply (comp_axp_iff x x' T HF1x HF12x' Hagx); exact HaxT12|].
    apply (comp_cov_lt_iff x x' S T HF1x HF12x' Hagx HdisjS HdisjT); exact Hclt12.
  - pose proof (comp_axp_disjoint_F12 x' S HF12x' Hax) as HdisjS.
    split; [apply (comp_axp_iff x x' S HF1x HF12x' Hagx); exact Hax|].
    intros T HaxT1 Hclt1.
    pose proof (comp_axp_disjoint_F1 x T HF1x HaxT1) as HdisjT.
    apply (Hmax T); [apply (comp_axp_iff x x' T HF1x HF12x' Hagx); exact HaxT1|].
    apply (comp_cov_lt_iff x x' S T HF1x HF12x' Hagx HdisjS HdisjT); exact Hclt1.
Qed.

Theorem d_component_ftu_invariance :
  ConstrainedFTU n isP F1 kappa <-> ConstrainedFTU n isP F12 kappa.
Proof.
  split; [apply ftu_subspace|].
  intros Hftu12 x y HF1x HF1y HagN.
  destruct (comp_partner_in_F12 x HF1x) as [x' [HF12x' [Hagx Hkx]]].
  destruct (comp_partner_in_F12 y HF1y) as [y' [HF12y' [Hagy Hky]]].
  (* Notice: we splice z0 into BOTH x and y on mask, so x' and y' agree on mask too! *)
  destruct Hnonempty as [z0 HF12z0].
  unfold conj_space in HF12z0; rewrite andb_true_iff in HF12z0.
  set (x0 := splice mask z0 x).
  set (y0 := splice mask z0 y).
  assert (HF12x0 : F12 x0 = true).
  { unfold F12, conj_space; rewrite andb_true_iff; split.
    - apply Hprod1; [exact (proj1 HF12z0) | exact HF1x].
    - rewrite <- (proj2 HF12z0); apply Hdep2; intros i Hi Hm; unfold x0, splice; rewrite Hm; reflexivity. }
  assert (HF12y0 : F12 y0 = true).
  { unfold F12, conj_space; rewrite andb_true_iff; split.
    - apply Hprod1; [exact (proj1 HF12z0) | exact HF1y].
    - rewrite <- (proj2 HF12z0); apply Hdep2; intros i Hi Hm; unfold y0, splice; rewrite Hm; reflexivity. }
  assert (Hkx0 : kappa x0 = kappa x).
  { apply Hindep; [unfold F12, conj_space in HF12x0; rewrite andb_true_iff in HF12x0; exact (proj1 HF12x0) | exact HF1x|].
    intros i Hi Hm; unfold x0, splice; rewrite Hm; reflexivity. }
  assert (Hky0 : kappa y0 = kappa y).
  { apply Hindep; [unfold F12, conj_space in HF12y0; rewrite andb_true_iff in HF12y0; exact (proj1 HF12y0) | exact HF1y|].
    intros i Hi Hm; unfold y0, splice; rewrite Hm; reflexivity. }
  rewrite <- Hkx0, <- Hky0.
  apply Hftu12; [exact HF12x0 | exact HF12y0|].
  intros i Hi HPi. unfold x0, y0, splice. destruct (mask i); [reflexivity | apply HagN; auto].
Qed.

Theorem d_component_exist_invariance :
  ExistFair n isP F1 kappa <-> ExistFair n isP F12 kappa.
Proof.
  unfold ExistFair. rewrite d_component_ftu_invariance. split; intros [Hftu Hex]; split; auto.
  - intros x HF12x.
    assert (HF1x : F1 x = true) by (unfold F12, conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x)).
    destruct (Hex x HF1x) as [S [HpiS HfairS]].
    exists S. split; [|exact HfairS].
    apply (d_component_exact_pi_invariance x x S HF1x HF12x (fun _ _ _ => eq_refl)); exact HpiS.
  - intros x HF1x.
    destruct (comp_partner_in_F12 x HF1x) as [x' [HF12x' [Hagx _]]].
    destruct (Hex x' HF12x') as [S [HpiS HfairS]].
    exists S. split; [|exact HfairS].
    apply (d_component_exact_pi_invariance x x' S HF1x HF12x' Hagx); exact HpiS.
Qed.

Theorem d_component_univ_invariance :
  UnivFair n isP F1 kappa <-> UnivFair n isP F12 kappa.
Proof.
  unfold UnivFair. rewrite d_component_ftu_invariance. split; intros [Hftu Hun]; split; auto.
  - intros x HF12x [S [HpiS HunS]].
    assert (HF1x : F1 x = true) by (unfold F12, conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x)).
    apply (Hun x HF1x). exists S. split; [|exact HunS].
    apply (d_component_exact_pi_invariance x x S HF1x HF12x (fun _ _ _ => eq_refl)); exact HpiS.
  - intros x HF1x [S [HpiS HunS]].
    destruct (comp_partner_in_F12 x HF1x) as [x' [HF12x' [Hagx _]]].
    apply (Hun x' HF12x'). exists S. split; [|exact HunS].
    apply (d_component_exact_pi_invariance x x' S HF1x HF12x' Hagx); exact HpiS.
Qed.

End ComponentPruning.

(* ========================================================================= *)
(* Section 6: Regime C1 — Arbitrary Cross C1, Disjoint Pure-P Constraint C2  *)
(*   P2 (mask) <= P is variable-disjoint from C1 (free_on n P2 F1), and C2   *)
(*   depends only on P2 (depends_on n P2 C2).                                *)
(* ========================================================================= *)

Lemma free_on_implies_product_split : forall n mask F,
  free_on n mask F -> product_split n mask F.
Proof.
  intros n mask F Hfree x y HFx HFy. apply Hfree; exact HFy.
Qed.

(* Generalized Prop 13 under arbitrary cross-constraints *)
Theorem c1_unfair_up : forall n isP P2 F1 C2 kappa x,
  ext_inst n F1 -> ext_inst n kappa ->
  sub_le n P2 isP ->
  free_on n P2 F1 ->
  depends_on n P2 C2 ->
  conj_space F1 C2 x = true ->
  HasUnfairPI n isP (conj_space F1 C2) kappa x ->
  HasUnfairPI n isP F1 kappa x.
Proof.
  intros n isP P2 F1 C2 kappa x HextF1 HextK HP2sub Hfree1 Hdep2 HF12x [T [HpiT HunT]].
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n P2 C2 Hdep2)]).
  assert (HF1x : F1 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x)).
  assert (HC2x : C2 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj2 HF12x)).
  set (T' := sub_union T P2).
  assert (HWT' : WeakAXp n F1 kappa x T').
  { intros y HF1y HagT'.
    assert (HC2y : C2 y = true).
    { rewrite <- HC2x. apply Hdep2. intros i Hi HP2i. symmetry. apply HagT'; [exact Hi | unfold T', sub_union; rewrite HP2i, orb_true_r; reflexivity]. }
    apply (proj1 (proj1 HpiT)); [unfold conj_space; rewrite HF1y, HC2y; reflexivity|].
    intros i Hi HTi. apply HagT'; [exact Hi | unfold T', sub_union; rewrite HTi; reflexivity]. }
  destruct (weak_axp_subsumed_by_pi n F1 kappa x T' HextF1 HextK HWT') as [S [HpiS HcleT'S]].
  destruct (fair_or_unfair_sub n isP S) as [HfairS | HunfairS]; [| exists S; split; assumption].
  (* S is a fair PI in F1; we prove T itself is an unfair PI in F1! *)
  assert (HSdisjP2 : forall i, i < n -> S i = true -> P2 i = false).
  { intros i Hi HSi. destruct (P2 i) eqn:HP2i; [|reflexivity].
    pose proof (HP2sub i Hi HP2i) as HPi. rewrite (HfairS i Hi HSi) in HPi; discriminate. }
  assert (HWS12 : WeakAXp n (conj_space F1 C2) kappa x S)
    by (apply weak_axp_subspace; exact (proj1 (proj1 HpiS))).
  assert (HcleTS12 : cov_le n (conj_space F1 C2) x T S).
  { intros y HF12y HagT.
    unfold conj_space in HF12y; rewrite andb_true_iff in HF12y.
    set (z := splice P2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact (proj1 HF12y)).
    assert (HagT'z : agree_on n T' x z).
    { intros i Hi HT'i. unfold z, splice. destruct (P2 i) eqn:HP2i; [reflexivity|].
      unfold T', sub_union in HT'i. rewrite HP2i, orb_false_r in HT'i. apply HagT; assumption. }
    specialize (HcleT'S z HF1z HagT'z).
    intros i Hi HSi. specialize (HcleT'S i Hi HSi).
    unfold z, splice in HcleT'S. rewrite (HSdisjP2 i Hi HSi) in HcleT'S. exact HcleT'S. }
  assert (HcleST12 : cov_le n (conj_space F1 C2) x S T)
    by (apply (pi_maximal_over_weak_axp n (conj_space F1 C2) kappa x T S Hext12 HextK HpiT HWS12 HcleTS12)).
  assert (HTdisjP2 : forall i, i < n -> T i = true -> P2 i = false).
  { intros i Hi HTi. destruct (P2 i) eqn:HP2i; [|reflexivity].
    exfalso.
    set (T1 := sub_diff T P2).
    assert (Hlt : sub_lt n T1 T).
    { split.
      - intros j Hj HT1j. unfold T1, sub_diff in HT1j. rewrite andb_true_iff in HT1j; exact (proj1 HT1j).
      - exists i. repeat split; [exact Hi | unfold T1, sub_diff; rewrite HTi, HP2i; reflexivity | exact HTi]. }
    apply (proj2 (proj1 HpiT) T1 Hlt).
    intros y HF12y HagT1.
    assert (HF1y : F1 y = true) by (unfold conj_space in HF12y; rewrite andb_true_iff in HF12y; exact (proj1 HF12y)).
    set (z := splice P2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact HF1y).
    assert (HC2z : C2 z = true).
    { rewrite <- HC2x. apply Hdep2. intros j Hj HP2j. unfold z, splice. rewrite HP2j. reflexivity. }
    assert (HF12z : conj_space F1 C2 z = true) by (unfold conj_space; rewrite HF1z, HC2z; reflexivity).
    assert (HagTz : agree_on n T x z).
    { intros j Hj HTj. unfold z, splice. destruct (P2 j) eqn:HP2j; [reflexivity|].
      apply HagT1; [exact Hj | unfold T1, sub_diff; rewrite HTj, HP2j; reflexivity]. }
    assert (HagSz : agree_on n S x z) by (apply HcleTS12; assumption).
    assert (HagSy : agree_on n S x y).
    { intros j Hj HSj. specialize (HagSz j Hj HSj). unfold z, splice in HagSz.
      rewrite (HSdisjP2 j Hj HSj) in HagSz. exact HagSz. }
    apply HWS12; assumption. }
  assert (HcleTS1 : cov_le n F1 x T S).
  { intros y HF1y HagT.
    set (z := splice P2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact HF1y).
    assert (HC2z : C2 z = true).
    { rewrite <- HC2x. apply Hdep2. intros j Hj HP2j. unfold z, splice. rewrite HP2j. reflexivity. }
    assert (HF12z : conj_space F1 C2 z = true) by (unfold conj_space; rewrite HF1z, HC2z; reflexivity).
    assert (HagTz : agree_on n T x z).
    { intros j Hj HTj. unfold z, splice. rewrite (HTdisjP2 j Hj HTj). apply HagT; assumption. }
    specialize (HcleTS12 z HF12z HagTz).
    intros j Hj HSj. specialize (HcleTS12 j Hj HSj).
    unfold z, splice in HcleTS12. rewrite (HSdisjP2 j Hj HSj) in HcleTS12. exact HcleTS12. }
  assert (HcleST1 : cov_le n F1 x S T).
  { intros y HF1y HagS.
    set (z := splice P2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact HF1y).
    assert (HC2z : C2 z = true).
    { rewrite <- HC2x. apply Hdep2. intros j Hj HP2j. unfold z, splice. rewrite HP2j. reflexivity. }
    assert (HF12z : conj_space F1 C2 z = true) by (unfold conj_space; rewrite HF1z, HC2z; reflexivity).
    assert (HagSz : agree_on n S x z).
    { intros j Hj HSj. unfold z, splice. rewrite (HSdisjP2 j Hj HSj). apply HagS; assumption. }
    specialize (HcleST12 z HF12z HagSz).
    intros j Hj HTj. specialize (HcleST12 j Hj HTj).
    unfold z, splice in HcleST12. rewrite (HTdisjP2 j Hj HTj) in HcleST12. exact HcleST12. }
  (* Exhibit T as an unfair PI in F1 *)
  exists T. split; [|exact HunT].
  split.
  - (* AXp in F1 *)
    split.
    + intros y HF1y HagT. apply (proj1 (proj1 HpiS)); [exact HF1y | apply HcleTS1; assumption].
    + intros U HltU HWU1. apply (proj2 (proj1 HpiT) U HltU). apply weak_axp_subspace; exact HWU1.
  - (* PI maximality in F1: cov_1(T) = cov_1(S) and S is a PI in F1 *)
    intros U HaxU [HcleTU [y [HF1y [HagU HnT]]]].
    apply (proj2 HpiS U HaxU).
    split; [apply (cov_le_trans n F1 x S T U HcleST1 HcleTU)|].
    exists y. repeat split; [exact HF1y | exact HagU|].
    intro HagS. apply HnT. apply HcleST1; assumption.
Qed.

(* Key Lemma: Constrained FTU on F1 forces kappa independent of disjoint P2 *)
Lemma c1_ftu_decouples_P2 : forall n isP P2 F1 kappa,
  sub_le n P2 isP ->
  ConstrainedFTU n isP F1 kappa ->
  indep_on n P2 F1 kappa.
Proof.
  intros n isP P2 F1 kappa HP2sub Hftu x y HF1x HF1y HagOut.
  apply Hftu; [exact HF1x | exact HF1y|].
  intros i Hi HPi. apply HagOut; [exact Hi|].
  destruct (P2 i) eqn:HP2i; [|reflexivity].
  pose proof (HP2sub i Hi HP2i) as Hc. rewrite HPi in Hc; discriminate.
Qed.

Theorem c1_ftu_exact_pi_invariance : forall n isP P2 F1 C2 kappa x x' S,
  sub_le n P2 isP ->
  free_on n P2 F1 ->
  depends_on n P2 C2 ->
  (exists z0, conj_space F1 C2 z0 = true) ->
  ConstrainedFTU n isP F1 kappa ->
  F1 x = true -> conj_space F1 C2 x' = true ->
  (forall i, i < n -> P2 i = false -> x' i = x i) ->
  (PI_exp n F1 kappa x S <-> PI_exp n (conj_space F1 C2) kappa x' S).
Proof.
  intros n isP P2 F1 C2 kappa x x' S HP2sub Hfree1 Hdep2 Hne Hftu HF1x HF12x' Hagx.
  apply (d_component_exact_pi_invariance n P2 F1 C2 kappa
           (free_on_implies_product_split n P2 F1 Hfree1) Hdep2
           (c1_ftu_decouples_P2 n isP P2 F1 kappa HP2sub Hftu) Hne x x' S HF1x HF12x' Hagx).
Qed.

Theorem c1_ftu_exist_invariance : forall n isP P2 F1 C2 kappa,
  sub_le n P2 isP ->
  free_on n P2 F1 ->
  depends_on n P2 C2 ->
  (exists z0, conj_space F1 C2 z0 = true) ->
  ConstrainedFTU n isP F1 kappa ->
  (ExistFair n isP F1 kappa <-> ExistFair n isP (conj_space F1 C2) kappa).
Proof.
  intros n isP P2 F1 C2 kappa HP2sub Hfree1 Hdep2 Hne Hftu.
  apply (d_component_exist_invariance n isP P2 F1 C2 kappa
           (free_on_implies_product_split n P2 F1 Hfree1) Hdep2
           (c1_ftu_decouples_P2 n isP P2 F1 kappa HP2sub Hftu) Hne).
Qed.

Theorem c1_ftu_univ_invariance : forall n isP P2 F1 C2 kappa,
  sub_le n P2 isP ->
  free_on n P2 F1 ->
  depends_on n P2 C2 ->
  (exists z0, conj_space F1 C2 z0 = true) ->
  ConstrainedFTU n isP F1 kappa ->
  (UnivFair n isP F1 kappa <-> UnivFair n isP (conj_space F1 C2) kappa).
Proof.
  intros n isP P2 F1 C2 kappa HP2sub Hfree1 Hdep2 Hne Hftu.
  apply (d_component_univ_invariance n isP P2 F1 C2 kappa
           (free_on_implies_product_split n P2 F1 Hfree1) Hdep2
           (c1_ftu_decouples_P2 n isP P2 F1 kappa HP2sub Hftu) Hne).
Qed.

(* Unconditional classifier-level preservation (no FTU hypothesis needed!) *)
Theorem c1_exist_down : forall n isP P2 F1 C2 kappa,
  sub_le n P2 isP ->
  free_on n P2 F1 ->
  depends_on n P2 C2 ->
  (exists z0, conj_space F1 C2 z0 = true) ->
  ExistFair n isP F1 kappa ->
  ExistFair n isP (conj_space F1 C2) kappa.
Proof.
  intros n isP P2 F1 C2 kappa HP2sub Hfree1 Hdep2 Hne Hex1.
  apply (c1_ftu_exist_invariance n isP P2 F1 C2 kappa HP2sub Hfree1 Hdep2 Hne (proj1 Hex1)).
  exact Hex1.
Qed.

Theorem c1_univ_down : forall n isP P2 F1 C2 kappa,
  sub_le n P2 isP ->
  free_on n P2 F1 ->
  depends_on n P2 C2 ->
  (exists z0, conj_space F1 C2 z0 = true) ->
  UnivFair n isP F1 kappa ->
  UnivFair n isP (conj_space F1 C2) kappa.
Proof.
  intros n isP P2 F1 C2 kappa HP2sub Hfree1 Hdep2 Hne Hun1.
  apply (c1_ftu_univ_invariance n isP P2 F1 C2 kappa HP2sub Hfree1 Hdep2 Hne (proj1 Hun1)).
  exact Hun1.
Qed.

(* ========================================================================= *)
(* Section 7: Regime C2 (Singleton Freeze) — Disjoint Pure-N with |F2| = 1   *)
(* ========================================================================= *)

Definition singleton_on (n : nat) (mask : nat -> bool) (C : Inst -> bool) : Prop :=
  forall x y, C x = true -> C y = true -> forall i, i < n -> mask i = true -> x i = y i.

Lemma singleton_axp_disjoint : forall n mask F1 C2 kappa x A,
  depends_on n mask C2 ->
  singleton_on n mask C2 ->
  conj_space F1 C2 x = true ->
  AXp n (conj_space F1 C2) kappa x A ->
  forall i, i < n -> A i = true -> mask i = false.
Proof.
  intros n mask F1 C2 kappa x A Hdep2 Hsing HF12x [HWA HminA] i Hi HAi.
  destruct (mask i) eqn:Hmi; [|reflexivity].
  exfalso.
  assert (HC2x : C2 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj2 HF12x)).
  set (A1 := sub_diff A mask).
  assert (Hlt : sub_lt n A1 A).
  { split.
    - intros j Hj HA1j. unfold A1, sub_diff in HA1j. rewrite andb_true_iff in HA1j; exact (proj1 HA1j).
    - exists i. repeat split; [exact Hi | unfold A1, sub_diff; rewrite HAi, Hmi; reflexivity | exact HAi]. }
  apply (HminA A1 Hlt).
  intros y HF12y HagA1.
  assert (HC2y : C2 y = true) by (unfold conj_space in HF12y; rewrite andb_true_iff in HF12y; exact (proj2 HF12y)).
  apply HWA; [exact HF12y|].
  intros j Hj HAj. destruct (mask j) eqn:Hmj.
  - apply (Hsing x y HC2x HC2y j Hj Hmj).
  - apply HagA1; [exact Hj | unfold A1, sub_diff; rewrite HAj, Hmj; reflexivity].
Qed.

Theorem c2_singleton_fair_up : forall n isP N2 F1 C2 kappa x,
  ext_inst n F1 -> ext_inst n kappa ->
  sub_le n N2 (fun i => negb (isP i)) ->
  free_on n N2 F1 ->
  depends_on n N2 C2 ->
  singleton_on n N2 C2 ->
  conj_space F1 C2 x = true ->
  HasFairPI n isP (conj_space F1 C2) kappa x ->
  HasFairPI n isP F1 kappa x.
Proof.
  intros n isP N2 F1 C2 kappa x HextF1 HextK HN2sub Hfree1 Hdep2 Hsing HF12x [S [HpiS HfairS]].
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n N2 C2 Hdep2)]).
  assert (HC2x : C2 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj2 HF12x)).
  pose proof (singleton_axp_disjoint n N2 F1 C2 kappa x S Hdep2 Hsing HF12x (proj1 HpiS)) as HSdisjN2.
  set (S' := sub_union S N2).
  assert (HWS' : WeakAXp n F1 kappa x S').
  { intros y HF1y HagS'.
    assert (HC2y : C2 y = true).
    { rewrite <- HC2x. apply Hdep2. intros i Hi HN2i. symmetry.
      apply HagS'; [exact Hi | unfold S', sub_union; rewrite HN2i, orb_true_r; reflexivity]. }
    apply (proj1 (proj1 HpiS)); [unfold conj_space; rewrite HF1y, HC2y; reflexivity|].
    intros i Hi HSi. apply HagS'; [exact Hi | unfold S', sub_union; rewrite HSi; reflexivity]. }
  destruct (weak_axp_subsumed_by_pi n F1 kappa x S' HextF1 HextK HWS') as [T [HpiT HcleS'T]].
  destruct (fair_or_unfair_sub n isP T) as [HfairT | _]; [exists T; split; assumption|].
  (* Even if T is unfair, we construct a fair PI with the EXACT same coverage as T in F1! *)
  set (T1 := sub_diff T N2).
  set (T2 := sub_inter T N2).
  assert (HWT1_12 : WeakAXp n (conj_space F1 C2) kappa x T1).
  { intros y HF12y HagT1.
    unfold conj_space in HF12y; rewrite andb_true_iff in HF12y.
    apply (proj1 (proj1 HpiT)); [exact (proj1 HF12y)|].
    intros i Hi HTi. destruct (N2 i) eqn:HN2i.
    - apply (Hsing x y HC2x (proj2 HF12y) i Hi HN2i).
    - apply HagT1; [exact Hi | unfold T1, sub_diff; rewrite HTi, HN2i; reflexivity]. }
  assert (HcleST1_12 : cov_le n (conj_space F1 C2) x S T1).
  { intros y HF12y HagS.
    unfold conj_space in HF12y; rewrite andb_true_iff in HF12y.
    assert (HagS'y : agree_on n S' x y).
    { intros i Hi HS'i. unfold S', sub_union in HS'i. rewrite orb_true_iff in HS'i.
      destruct HS'i as [HSi | HN2i]; [apply HagS; auto | apply (Hsing x y HC2x (proj2 HF12y) i Hi HN2i)]. }
    specialize (HcleS'T y (proj1 HF12y) HagS'y).
    intros i Hi HT1i. unfold T1, sub_diff in HT1i; rewrite andb_true_iff in HT1i.
    apply HcleS'T; [exact Hi | exact (proj1 HT1i)]. }
  assert (HcleT1S_12 : cov_le n (conj_space F1 C2) x T1 S)
    by (apply (pi_maximal_over_weak_axp n (conj_space F1 C2) kappa x S T1 Hext12 HextK HpiS HWT1_12 HcleST1_12)).
  (* Build S'' = S \/ T2 (still fair since S <= N and T2 <= N2 <= N!) with cov_1(S'') = cov_1(T) *)
  set (S'' := sub_union S T2).
  assert (HfairS'' : is_fair_sub n isP S'').
  { intros i Hi HS''i. unfold S'', sub_union in HS''i; rewrite orb_true_iff in HS''i.
    destruct HS''i as [HSi | HT2i]; [apply HfairS; auto|].
    unfold T2, sub_inter in HT2i; rewrite andb_true_iff in HT2i.
    pose proof (HN2sub i Hi (proj2 HT2i)) as Hni. apply negb_true_iff in Hni; exact Hni. }
  assert (HcleS''T1 : cov_le n F1 x S'' T).
  { intros y HF1y HagS''.
    set (z := splice N2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact HF1y).
    assert (HC2z : C2 z = true).
    { rewrite <- HC2x. apply Hdep2. intros j Hj HN2j. unfold z, splice. rewrite HN2j. reflexivity. }
    assert (HF12z : conj_space F1 C2 z = true) by (unfold conj_space; rewrite HF1z, HC2z; reflexivity).
    assert (HagSz : agree_on n S x z).
    { intros j Hj HSj. unfold z, splice. rewrite (HSdisjN2 j Hj HSj).
      apply HagS''; [exact Hj | unfold S'', sub_union; rewrite HSj; reflexivity]. }
    specialize (HcleST1_12 z HF12z HagSz).
    intros j Hj HTj. destruct (N2 j) eqn:HN2j.
    - apply HagS''; [exact Hj | unfold S'', sub_union, T2, sub_inter; rewrite HTj, HN2j, orb_true_r; reflexivity].
    - specialize (HcleST1_12 j Hj). unfold T1, sub_diff, z, splice in HcleST1_12.
      rewrite HTj, HN2j in HcleST1_12. apply HcleST1_12; reflexivity. }
  assert (HcleTS''1 : cov_le n F1 x T S'').
  { intros y HF1y HagT.
    set (z := splice N2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact HF1y).
    assert (HC2z : C2 z = true).
    { rewrite <- HC2x. apply Hdep2. intros j Hj HN2j. unfold z, splice. rewrite HN2j. reflexivity. }
    assert (HF12z : conj_space F1 C2 z = true) by (unfold conj_space; rewrite HF1z, HC2z; reflexivity).
    assert (HagT1z : agree_on n T1 x z).
    { intros j Hj HT1j. unfold T1, sub_diff in HT1j; rewrite andb_true_iff, negb_true_iff in HT1j.
      unfold z, splice. rewrite (proj2 HT1j). apply HagT; [exact Hj | exact (proj1 HT1j)]. }
    specialize (HcleT1S_12 z HF12z HagT1z).
    intros j Hj HS''j. unfold S'', sub_union in HS''j; rewrite orb_true_iff in HS''j.
    destruct HS''j as [HSj | HT2j].
    - specialize (HcleT1S_12 j Hj HSj). unfold z, splice in HcleT1S_12.
      rewrite (HSdisjN2 j Hj HSj) in HcleT1S_12. exact HcleT1S_12.
    - unfold T2, sub_inter in HT2j; rewrite andb_true_iff in HT2j. apply HagT; [exact Hj | exact (proj1 HT2j)]. }
  assert (HWS''1 : WeakAXp n F1 kappa x S'').
  { intros y HF1y HagS''. apply (proj1 (proj1 HpiT)); [exact HF1y | apply HcleS''T1; assumption]. }
  destruct (weak_axp_contains_axp n F1 kappa x S'' HextF1 HextK HWS''1) as [A [HaxA HleAS'']].
  exists A. split.
  - split; [exact HaxA|].
    intros U HaxU [HcleAU [y [HF1y [HagU HnA]]]].
    apply (proj2 HpiT U HaxU).
    split.
    + apply (cov_le_trans n F1 x T S'' U HcleTS''1).
      apply (cov_le_trans n F1 x S'' A U (sub_le_implies_cov_le n F1 x A S'' HleAS'') HcleAU).
    + exists y. repeat split; [exact HF1y | exact HagU|].
      intro HagT. apply HnA. apply (sub_le_implies_cov_le n F1 x A S'' HleAS'' y HF1y).
      apply HcleTS''1; assumption.
  - intros i Hi HAi. apply HfairS''; [exact Hi | apply HleAS''; assumption].
Qed.

Theorem c2_singleton_unfair_up : forall n isP N2 F1 C2 kappa x,
  ext_inst n F1 -> ext_inst n kappa ->
  sub_le n N2 (fun i => negb (isP i)) ->
  free_on n N2 F1 ->
  depends_on n N2 C2 ->
  singleton_on n N2 C2 ->
  conj_space F1 C2 x = true ->
  HasUnfairPI n isP (conj_space F1 C2) kappa x ->
  HasUnfairPI n isP F1 kappa x.
Proof.
  intros n isP N2 F1 C2 kappa x HextF1 HextK HN2sub Hfree1 Hdep2 Hsing HF12x [T [HpiT [p0 [Hp0 [HTp0 HPp0]]]]].
  assert (Hext12 : ext_inst n (conj_space F1 C2))
    by (apply ext_conj_space; [exact HextF1 | apply (ext_of_depends_on n N2 C2 Hdep2)]).
  assert (HC2x : C2 x = true) by (unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj2 HF12x)).
  pose proof (singleton_axp_disjoint n N2 F1 C2 kappa x T Hdep2 Hsing HF12x (proj1 HpiT)) as HTdisjN2.
  set (T' := sub_union T N2).
  assert (HWT' : WeakAXp n F1 kappa x T').
  { intros y HF1y HagT'.
    assert (HC2y : C2 y = true).
    { rewrite <- HC2x. apply Hdep2. intros i Hi HN2i. symmetry.
      apply HagT'; [exact Hi | unfold T', sub_union; rewrite HN2i, orb_true_r; reflexivity]. }
    apply (proj1 (proj1 HpiT)); [unfold conj_space; rewrite HF1y, HC2y; reflexivity|].
    intros i Hi HTi. apply HagT'; [exact Hi | unfold T', sub_union; rewrite HTi; reflexivity]. }
  destruct (weak_axp_subsumed_by_pi n F1 kappa x T' HextF1 HextK HWT') as [S [HpiS HcleT'S]].
  destruct (fair_or_unfair_sub n isP S) as [_ | HunfairS]; [| exists S; split; assumption].
  (* S is a PI in F1; lift T to T'' = T \/ (S /\ N2) with cov_1(T'') = cov_1(S) *)
  set (S1 := sub_diff S N2).
  set (S2 := sub_inter S N2).
  assert (HWS1_12 : WeakAXp n (conj_space F1 C2) kappa x S1).
  { intros y HF12y HagS1.
    unfold conj_space in HF12y; rewrite andb_true_iff in HF12y.
    apply (proj1 (proj1 HpiS)); [exact (proj1 HF12y)|].
    intros i Hi HSi. destruct (N2 i) eqn:HN2i.
    - apply (Hsing x y HC2x (proj2 HF12y) i Hi HN2i).
    - apply HagS1; [exact Hi | unfold S1, sub_diff; rewrite HSi, HN2i; reflexivity]. }
  assert (HcleTS1_12 : cov_le n (conj_space F1 C2) x T S1).
  { intros y HF12y HagT.
    unfold conj_space in HF12y; rewrite andb_true_iff in HF12y.
    assert (HagT'y : agree_on n T' x y).
    { intros i Hi HT'i. unfold T', sub_union in HT'i. rewrite orb_true_iff in HT'i.
      destruct HT'i as [HTi | HN2i]; [apply HagT; auto | apply (Hsing x y HC2x (proj2 HF12y) i Hi HN2i)]. }
    specialize (HcleT'S y (proj1 HF12y) HagT'y).
    intros i Hi HS1i. unfold S1, sub_diff in HS1i; rewrite andb_true_iff in HS1i.
    apply HcleT'S; [exact Hi | exact (proj1 HS1i)]. }
  assert (HcleS1T_12 : cov_le n (conj_space F1 C2) x S1 T)
    by (apply (pi_maximal_over_weak_axp n (conj_space F1 C2) kappa x T S1 Hext12 HextK HpiT HWS1_12 HcleTS1_12)).
  set (T'' := sub_union T S2).
  assert (HcleT''S1 : cov_le n F1 x T'' S).
  { intros y HF1y HagT''.
    set (z := splice N2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact HF1y).
    assert (HC2z : C2 z = true).
    { rewrite <- HC2x. apply Hdep2. intros j Hj HN2j. unfold z, splice. rewrite HN2j. reflexivity. }
    assert (HF12z : conj_space F1 C2 z = true) by (unfold conj_space; rewrite HF1z, HC2z; reflexivity).
    assert (HagTz : agree_on n T x z).
    { intros j Hj HTj. unfold z, splice. rewrite (HTdisjN2 j Hj HTj).
      apply HagT''; [exact Hj | unfold T'', sub_union; rewrite HTj; reflexivity]. }
    specialize (HcleTS1_12 z HF12z HagTz).
    intros j Hj HSj. destruct (N2 j) eqn:HN2j.
    - apply HagT''; [exact Hj | unfold T'', sub_union, S2, sub_inter; rewrite HSj, HN2j, orb_true_r; reflexivity].
    - specialize (HcleTS1_12 j Hj). unfold S1, sub_diff, z, splice in HcleTS1_12.
      rewrite HSj, HN2j in HcleTS1_12. apply HcleTS1_12; reflexivity. }
  assert (HcleST''1 : cov_le n F1 x S T'').
  { intros y HF1y HagS.
    set (z := splice N2 x y).
    assert (HF1z : F1 z = true) by (apply Hfree1; exact HF1y).
    assert (HC2z : C2 z = true).
    { rewrite <- HC2x. apply Hdep2. intros j Hj HN2j. unfold z, splice. rewrite HN2j. reflexivity. }
    assert (HF12z : conj_space F1 C2 z = true) by (unfold conj_space; rewrite HF1z, HC2z; reflexivity).
    assert (HagS1z : agree_on n S1 x z).
    { intros j Hj HS1j. unfold S1, sub_diff in HS1j; rewrite andb_true_iff, negb_true_iff in HS1j.
      unfold z, splice. rewrite (proj2 HS1j). apply HagS; [exact Hj | exact (proj1 HS1j)]. }
    specialize (HcleS1T_12 z HF12z HagS1z).
    intros j Hj HT''j. unfold T'', sub_union in HT''j; rewrite orb_true_iff in HT''j.
    destruct HT''j as [HTj | HS2j].
    - specialize (HcleS1T_12 j Hj HTj). unfold z, splice in HcleS1T_12.
      rewrite (HTdisjN2 j Hj HTj) in HcleS1T_12. exact HcleS1T_12.
    - unfold S2, sub_inter in HS2j; rewrite andb_true_iff in HS2j. apply HagS; [exact Hj | exact (proj1 HS2j)]. }
  assert (HWT''1 : WeakAXp n F1 kappa x T'').
  { intros y HF1y HagT''. apply (proj1 (proj1 HpiS)); [exact HF1y | apply HcleT''S1; assumption]. }
  destruct (weak_axp_contains_axp n F1 kappa x T'' HextF1 HextK HWT''1) as [A [HaxA HleAT'']].
  (* Show p0 in A, because A \ N2 <= T is WeakAXp in F12, forcing A \ N2 = T! *)
  assert (HAp0 : A p0 = true).
  { destruct (A p0) eqn:HAp; [reflexivity|]. exfalso.
    set (A1 := sub_diff A N2).
    assert (HleA1T : sub_le n A1 T).
    { intros j Hj HA1j. unfold A1, sub_diff in HA1j; rewrite andb_true_iff, negb_true_iff in HA1j.
      specialize (HleAT'' j Hj (proj1 HA1j)).
      unfold T'', sub_union, S2, sub_inter in HleAT''.
      rewrite (proj2 HA1j), andb_false_r, orb_false_r in HleAT''. exact HleAT''. }
    assert (HltA1T : sub_lt n A1 T).
    { split; [exact HleA1T | exists p0; repeat split; [exact Hp0 | unfold A1, sub_diff; rewrite HAp; reflexivity | exact HTp0]]. }
    apply (proj2 (proj1 HpiT) A1 HltA1T).
    intros y HF12y HagA1.
    unfold conj_space in HF12y; rewrite andb_true_iff in HF12y.
    apply (proj1 HaxA); [exact (proj1 HF12y)|].
    intros j Hj HAj. destruct (N2 j) eqn:HN2j.
    - apply (Hsing x y HC2x (proj2 HF12y) j Hj HN2j).
    - apply HagA1; [exact Hj | unfold A1, sub_diff; rewrite HAj, HN2j; reflexivity]. }
  exists A. split.
  - split; [exact HaxA|].
    intros U HaxU [HcleAU [y [HF1y [HagU HnA]]]].
    apply (proj2 HpiS U HaxU).
    split.
    + apply (cov_le_trans n F1 x S T'' U HcleST''1).
      apply (cov_le_trans n F1 x T'' A U (sub_le_implies_cov_le n F1 x A T'' HleAT'') HcleAU).
    + exists y. repeat split; [exact HF1y | exact HagU|].
      intro HagS. apply HnA. apply (sub_le_implies_cov_le n F1 x A T'' HleAT'' y HF1y).
      apply HcleST''1; assumption.
  - exists p0. repeat split; assumption.
Qed.

Theorem c2_singleton_univ_down : forall n isP N2 F1 C2 kappa,
  ext_inst n F1 -> ext_inst n kappa ->
  sub_le n N2 (fun i => negb (isP i)) ->
  free_on n N2 F1 ->
  depends_on n N2 C2 ->
  singleton_on n N2 C2 ->
  UnivFair n isP F1 kappa ->
  UnivFair n isP (conj_space F1 C2) kappa.
Proof.
  intros n isP N2 F1 C2 kappa HextF1 HextK HN2sub Hfree1 Hdep2 Hsing [Hftu Hun].
  split; [apply ftu_subspace; exact Hftu|].
  intros x HF12x Hun12.
  apply (Hun x).
  - unfold conj_space in HF12x; rewrite andb_true_iff in HF12x; exact (proj1 HF12x).
  - apply (c2_singleton_unfair_up n isP N2 F1 C2 kappa x); auto.
Qed.

(* ========================================================================= *)
(* Section 8: Machine-Checked Counterexamples (B1, B2, C2) via Fast Reflection*)
(* ========================================================================= *)

Definition weak_axp_fast (n : nat) (valid : list Inst) (kappa : Inst -> bool) (x : Inst) (S : Sub) : bool :=
  forallb (fun y => implb (agree_on_b n S x y) (Bool.eqb (kappa y) (kappa x))) valid.

Definition cov_le_fast (n : nat) (valid : list Inst) (x : Inst) (A B : Sub) : bool :=
  forallb (fun y => implb (agree_on_b n A x y) (agree_on_b n B x y)) valid.

Definition cov_lt_fast (n : nat) (valid : list Inst) (x : Inst) (A B : Sub) : bool :=
  cov_le_fast n valid x A B &&
  existsb (fun y => agree_on_b n B x y && negb (agree_on_b n A x y)) valid.

Definition pis_fast (n : nat) (valid subs : list Inst) (kappa : Inst -> bool) (x : Inst) : list Sub :=
  let weak := filter (weak_axp_fast n valid kappa x) subs in
  let axps := filter (fun S => forallb (fun T => negb (sub_lt_b n T S)) weak) weak in
  filter (fun S => forallb (fun T => negb (cov_lt_fast n valid x S T)) axps) axps.

Definition ftu_fast (n : nat) (isP : nat -> bool) (valid : list Inst) (kappa : Inst -> bool) : bool :=
  forallb (fun x =>
    forallb (fun y => implb (agree_on_b n (fun i => negb (isP i)) x y)
                            (Bool.eqb (kappa x) (kappa y))) valid) valid.

Definition exist_fair_fast (n : nat) (isP : nat -> bool) (F kappa : Inst -> bool) : bool :=
  let subs  := all_vecs n in
  let valid := filter F subs in
  ftu_fast n isP valid kappa &&
  forallb (fun x => existsb (is_fair_sub_b n isP) (pis_fast n valid subs kappa x)) valid.

Definition univ_fair_fast (n : nat) (isP : nat -> bool) (F kappa : Inst -> bool) : bool :=
  let subs  := all_vecs n in
  let valid := filter F subs in
  ftu_fast n isP valid kappa &&
  forallb (fun x => negb (existsb (is_unfair_sub_b n isP) (pis_fast n valid subs kappa x))) valid.

Lemma weak_axp_fast_spec : forall n F kappa x S,
  ext_inst n F -> ext_inst n kappa ->
  (weak_axp_fast n (filter F (all_vecs n)) kappa x S = true <-> WeakAXp n F kappa x S).
Proof.
  intros n F kappa x S HextF HextK.
  rewrite <- (weak_axp_b_spec n F kappa x S HextF HextK).
  unfold weak_axp_fast, weak_axp_b. rewrite !forallb_forall. split.
  - intros H y Hy. destruct (F y) eqn:HFy; [|reflexivity].
    apply H. apply filter_In; split; assumption.
  - intros H y Hy. apply filter_In in Hy. destruct Hy as [Hy HFy].
    specialize (H y Hy). rewrite HFy in H. exact H.
Qed.

Lemma cov_le_fast_spec : forall n F x A B,
  ext_inst n F ->
  (cov_le_fast n (filter F (all_vecs n)) x A B = true <-> cov_le n F x A B).
Proof.
  intros n F x A B HextF. rewrite <- (cov_le_b_spec n F x A B HextF).
  unfold cov_le_fast, cov_le_b. rewrite !forallb_forall. split.
  - intros H y Hy. destruct (F y) eqn:HFy; [|reflexivity].
    apply H. apply filter_In; split; assumption.
  - intros H y Hy. apply filter_In in Hy. destruct Hy as [Hy HFy].
    specialize (H y Hy). rewrite HFy in H. exact H.
Qed.

Lemma cov_lt_fast_spec : forall n F x A B,
  ext_inst n F ->
  (cov_lt_fast n (filter F (all_vecs n)) x A B = true <-> cov_lt n F x A B).
Proof.
  intros n F x A B HextF. rewrite <- (cov_lt_b_spec n F x A B HextF).
  unfold cov_lt_fast, cov_lt_b. rewrite !andb_true_iff, cov_le_fast_spec, cov_le_b_spec, !existsb_exists; auto.
  split; intros [Hle [y [Hy Hby]]]; split; auto.
  - apply filter_In in Hy. destruct Hy as [Hy HFy]. exists y. split; [exact Hy|].
    rewrite andb_true_iff in Hby. rewrite HFy. simpl. rewrite andb_true_iff; exact Hby.
  - rewrite !andb_true_iff in Hby. destruct Hby as [[HFy H1] H2].
    exists y. split; [apply filter_In; split; assumption | rewrite H1, H2; reflexivity].
Qed.

Lemma in_pis_fast_spec : forall n F kappa x S,
  ext_inst n F -> ext_inst n kappa ->
  In S (pis_fast n (filter F (all_vecs n)) (all_vecs n) kappa x) <->
  (In S (all_vecs n) /\ PI_exp n F kappa x S).
Proof.
  intros n F kappa x S HextF HextK.
  set (subs := all_vecs n). set (valid := filter F subs).
  set (weak := filter (weak_axp_fast n valid kappa x) subs).
  set (axps := filter (fun U => forallb (fun T => negb (sub_lt_b n T U)) weak) weak).
  assert (Hweak_in : forall U, In U weak <-> In U subs /\ WeakAXp n F kappa x U).
  { intro U. unfold weak, valid, subs. rewrite filter_In, weak_axp_fast_spec; auto. reflexivity. }
  assert (Haxp_in : forall U, In U axps <-> In U subs /\ AXp n F kappa x U).
  { intro U. unfold axps. rewrite filter_In, Hweak_in, forallb_forall. split.
    - intros [[HU HWU] Hmin]. split; [exact HU|]. split; [exact HWU|].
      intros T Hlt HWT. destruct (all_vecs_complete n T) as [V [HV HVT]].
      assert (HVw : In V weak).
      { apply Hweak_in. split; [exact HV | apply (weak_axp_ext_sub n F kappa x T V); auto; intros i Hi; symmetry; apply HVT; exact Hi]. }
      specialize (Hmin V HVw). apply negb_true_iff in Hmin.
      assert (HltV : sub_lt_b n V U = true).
      { apply sub_lt_b_spec. destruct Hlt as [Hle [i [Hi [HTi HUi]]]]. split.
        - intros j Hj HVj. apply Hle; [exact Hj | rewrite <- (HVT j Hj); exact HVj].
        - exists i; rewrite (HVT i Hi); auto. }
      rewrite HltV in Hmin; discriminate.
    - intros [HU [HWU Hmin]]. split; [split; assumption|].
      intros T HT. apply Hweak_in in HT. destruct HT as [_ HWT].
      apply negb_true_iff. destruct (sub_lt_b n T U) eqn:Hlt; [|reflexivity].
      exfalso. apply (Hmin T); [apply sub_lt_b_spec; exact Hlt | exact HWT]. }
  unfold pis_fast. fold subs valid weak axps.
  rewrite filter_In, Haxp_in, forallb_forall. split.
  - intros [[HS HaxS] Hmax]. split; [exact HS|]. split; [exact HaxS|].
    intros T HaxT Hclt. destruct (all_vecs_complete n T) as [V [HV HVT]].
    assert (HVa : In V axps).
    { apply Haxp_in. split; [exact HV|]. destruct HaxT as [HWT HminT]. split.
      - apply (weak_axp_ext_sub n F kappa x T V); auto. intros i Hi; symmetry; apply HVT; exact Hi.
      - intros U [Hle [i [Hi [HUi HVi]]]]. apply HminT. split.
        + intros j Hj HUj. rewrite <- (HVT j Hj). apply Hle; auto.
        + exists i; rewrite <- (HVT i Hi); auto. }
    specialize (Hmax V HVa). apply negb_true_iff in Hmax.
    assert (HcltV : cov_lt_fast n valid x S V = true).
    { unfold valid, subs. apply cov_lt_fast_spec; auto. destruct Hclt as [Hcle [y [HFy [HagT HnS]]]]. split.
      - intros z HFz HagS i Hi HVi. rewrite (HVT i Hi) in HVi. apply Hcle; auto.
      - exists y; repeat split; auto. intros i Hi HVi. rewrite (HVT i Hi) in HVi. apply HagT; auto. }
    rewrite HcltV in Hmax; discriminate.
  - intros [HS [HaxS Hmax]]. split; [split; assumption|].
    intros T HT. apply Haxp_in in HT. destruct HT as [_ HaxT].
    apply negb_true_iff. destruct (cov_lt_fast n valid x S T) eqn:Hclt; [|reflexivity].
    exfalso. apply (Hmax T HaxT). unfold valid, subs in Hclt. apply cov_lt_fast_spec; auto.
Qed.

Lemma ftu_fast_spec : forall n isP F kappa,
  ext_inst n F -> ext_inst n kappa ->
  (ftu_fast n isP (filter F (all_vecs n)) kappa = true <-> ConstrainedFTU n isP F kappa).
Proof.
  intros n isP F kappa HextF HextK. unfold ftu_fast, ConstrainedFTU.
  rewrite forallb_forall. split.
  - intros H x y HFx HFy HagN.
    destruct (all_vecs_complete n x) as [vx [Hvx Hx]].
    destruct (all_vecs_complete n y) as [vy [Hvy Hy]].
    assert (Hvx' : In vx (filter F (all_vecs n))) by (apply filter_In; split; [exact Hvx | rewrite (HextF vx x Hx); exact HFx]).
    assert (Hvy' : In vy (filter F (all_vecs n))) by (apply filter_In; split; [exact Hvy | rewrite (HextF vy y Hy); exact HFy]).
    specialize (H vx Hvx'). rewrite forallb_forall in H. specialize (H vy Hvy').
    assert (Hagb : agree_on_b n (fun i => negb (isP i)) vx vy = true).
    { apply agree_on_b_spec. intros i Hi Hni. apply negb_true_iff in Hni.
      rewrite (Hx i Hi), (Hy i Hi). apply HagN; auto. }
    rewrite Hagb in H. simpl in H. apply Bool.eqb_prop in H.
    rewrite <- (HextK vx x Hx), <- (HextK vy y Hy); exact H.
  - intros H x Hx. apply filter_In in Hx. destruct Hx as [_ HFx].
    apply forallb_forall. intros y Hy. apply filter_In in Hy. destruct Hy as [_ HFy].
    destruct (agree_on_b n (fun i => negb (isP i)) x y) eqn:Hagb; [|reflexivity].
    simpl. apply Bool.eqb_true_iff. apply H; [exact HFx | exact HFy|].
    intros i Hi HPi. apply agree_on_b_spec in Hagb. apply Hagb; [exact Hi | rewrite HPi; reflexivity].
Qed.

Lemma pi_transfer_ext : forall n F kappa x v S,
  ext_inst n F -> ext_inst n kappa ->
  agree_n n v x ->
  PI_exp n F kappa v S -> PI_exp n F kappa x S.
Proof.
  intros n F kappa x v S HextF HextK Hvx [[HWS HminS] HmaxS]. repeat split.
  - intros y HFy Hag. rewrite <- (HextK v x Hvx). apply HWS; [exact HFy|].
    intros i Hi HSi. rewrite (Hvx i Hi). apply Hag; auto.
  - intros U HltU HWU. apply (HminS U HltU). intros y HFy Hag.
    rewrite (HextK v x Hvx). apply HWU; [exact HFy|].
    intros i Hi HUi. rewrite <- (Hvx i Hi). apply Hag; auto.
  - intros U [HWU HminU] [Hcle [y [HFy [HagU HnS]]]].
    apply (HmaxS U).
    + split.
      * intros z HFz Hag. rewrite (HextK v x Hvx). apply HWU; [exact HFz|].
        intros i Hi HUi. rewrite <- (Hvx i Hi). apply Hag; auto.
      * intros V HltV HWV. apply (HminU V HltV). intros z HFz Hag.
        rewrite <- (HextK v x Hvx). apply HWV; [exact HFz|].
        intros i Hi HVi. rewrite (Hvx i Hi). apply Hag; auto.
    + split.
      * intros z HFz HagS i Hi HUi. rewrite (Hvx i Hi). apply Hcle; [exact HFz| |exact Hi|exact HUi].
        intros j Hj HSj. rewrite <- (Hvx j Hj). apply HagS; auto.
      * exists y; repeat split; auto.
        -- intros i Hi HUi. rewrite (Hvx i Hi). apply HagU; auto.
        -- intro HagS. apply HnS. intros i Hi HSi. rewrite <- (Hvx i Hi). apply HagS; auto.
Qed.

Lemma pi_transfer_sub : forall n F kappa x S V,
  sub_eq n V S -> PI_exp n F kappa x S -> PI_exp n F kappa x V.
Proof.
  intros n F kappa x S V HVS [[HWS HminS] HmaxS]. repeat split.
  - apply (weak_axp_ext_sub n F kappa x S V); [intros i Hi; symmetry; apply HVS; exact Hi | exact HWS].
  - intros U [Hle [i [Hi [HUi HVi]]]]. apply HminS. split.
    + intros j Hj HUj. rewrite <- (HVS j Hj). apply Hle; auto.
    + exists i; rewrite <- (HVS i Hi); auto.
  - intros U HaxU [Hcle [y [HFy [HagU HnV]]]]. apply (HmaxS U HaxU). split.
    + intros z HFz HagS. apply Hcle; [exact HFz|]. intros i Hi HVi. rewrite (HVS i Hi) in HVi. apply HagS; auto.
    + exists y; repeat split; auto. intro HagS. apply HnV. intros i Hi HVi. rewrite (HVS i Hi) in HVi. apply HagS; auto.
Qed.

Lemma exist_fair_fast_spec : forall n isP F kappa,
  ext_inst n F -> ext_inst n kappa ->
  (exist_fair_fast n isP F kappa = true <-> ExistFair n isP F kappa).
Proof.
  intros n isP F kappa HextF HextK. unfold exist_fair_fast, ExistFair.
  rewrite andb_true_iff, ftu_fast_spec, forallb_forall; auto. split.
  - intros [Hftu Hall]. split; [exact Hftu|].
    intros x HFx. destruct (all_vecs_complete n x) as [v [Hv Hvx]].
    assert (Hv' : In v (filter F (all_vecs n))) by (apply filter_In; split; [exact Hv | rewrite (HextF v x Hvx); exact HFx]).
    specialize (Hall v Hv'). apply existsb_exists in Hall.
    destruct Hall as [S [HSin Hfair]].
    apply in_pis_fast_spec in HSin; auto. destruct HSin as [_ HpiS].
    exists S. split; [apply (pi_transfer_ext n F kappa x v S HextF HextK Hvx HpiS) | apply is_fair_sub_b_spec; exact Hfair].
  - intros [Hftu Hall]. split; [exact Hftu|].
    intros x Hx. apply filter_In in Hx. destruct Hx as [_ HFx].
    destruct (Hall x HFx) as [S [HpiS HfairS]].
    destruct (all_vecs_complete n S) as [V [HV HVS]].
    apply existsb_exists. exists V. split.
    + apply in_pis_fast_spec; auto. split; [exact HV | apply (pi_transfer_sub n F kappa x S V HVS HpiS)].
    + apply is_fair_sub_b_spec. intros i Hi HVi. apply HfairS; [exact Hi | rewrite <- (HVS i Hi); exact HVi].
Qed.

Lemma univ_fair_fast_spec : forall n isP F kappa,
  ext_inst n F -> ext_inst n kappa ->
  (univ_fair_fast n isP F kappa = true <-> UnivFair n isP F kappa).
Proof.
  intros n isP F kappa HextF HextK. unfold univ_fair_fast, UnivFair.
  rewrite andb_true_iff, ftu_fast_spec, forallb_forall; auto. split.
  - intros [Hftu Hall]. split; [exact Hftu|].
    intros x HFx [S [HpiS [i [Hi [HSi HPi]]]]].
    destruct (all_vecs_complete n x) as [v [Hv Hvx]].
    assert (Hv' : In v (filter F (all_vecs n))) by (apply filter_In; split; [exact Hv | rewrite (HextF v x Hvx); exact HFx]).
    specialize (Hall v Hv'). apply negb_true_iff in Hall.
    destruct (all_vecs_complete n S) as [V [HV HVS]].
    assert (Hex : existsb (is_unfair_sub_b n isP) (pis_fast n (filter F (all_vecs n)) (all_vecs n) kappa v) = true).
    { apply existsb_exists. exists V. split.
      - apply in_pis_fast_spec; auto. split; [exact HV|].
        apply (pi_transfer_sub n F kappa v S V HVS).
        apply (pi_transfer_ext n F kappa v x S HextF HextK); [intros j Hj; symmetry; apply Hvx; exact Hj | exact HpiS].
      - apply is_unfair_sub_b_spec. exists i. rewrite (HVS i Hi); auto. }
    rewrite Hex in Hall; discriminate.
  - intros [Hftu Hall]. split; [exact Hftu|].
    intros x Hx. apply filter_In in Hx. destruct Hx as [_ HFx].
    apply negb_true_iff.
    destruct (existsb (is_unfair_sub_b n isP) (pis_fast n (filter F (all_vecs n)) (all_vecs n) kappa x)) eqn:Hex; [|reflexivity].
    exfalso. apply existsb_exists in Hex. destruct Hex as [S [HSin HunS]].
    apply in_pis_fast_spec in HSin; auto.
    apply (Hall x HFx). exists S. split; [exact (proj2 HSin) | apply is_unfair_sub_b_spec; exact HunS].
Qed.

(* --- Counterexample 1: B2 Exist_down fails (n=3, overlapping pure-N) --- *)
Definition isP_0 (i : nat) : bool := i =? 0.
Definition isP_01 (i : nat) : bool := (i =? 0) || (i =? 1).

Definition b2e_F1 (x : Inst) : bool := Bool.eqb (x 0) (x 1 || x 2).
Definition b2e_C2 (x : Inst) : bool := negb (x 1 && x 2).
Definition b2e_k  (x : Inst) : bool := xorb (x 1) (x 2).

Theorem ce_b2_exist_down_fails :
  depends_on 3 (fun i => negb (isP_0 i)) b2e_C2 /\
  ExistFair 3 isP_0 b2e_F1 b2e_k /\
  ~ ExistFair 3 isP_0 (conj_space b2e_F1 b2e_C2) b2e_k.
Proof.
  assert (HeF1 : ext_inst 3 b2e_F1) by (intros x y H; unfold b2e_F1; rewrite (H 0), (H 1), (H 2); try lia; reflexivity).
  assert (HeC2 : depends_on 3 (fun i => negb (isP_0 i)) b2e_C2)
    by (intros x y H; unfold b2e_C2; rewrite (H 1), (H 2); try (unfold isP_0; simpl; lia || reflexivity); reflexivity).
  assert (HeF12 : ext_inst 3 (conj_space b2e_F1 b2e_C2)) by (apply ext_conj_space; [exact HeF1 | apply (ext_of_depends_on 3 _ _ HeC2)]).
  assert (HeK : ext_inst 3 b2e_k) by (intros x y H; unfold b2e_k; rewrite (H 1), (H 2); try lia; reflexivity).
  split; [exact HeC2 | split].
  - apply (exist_fair_fast_spec 3 isP_0 b2e_F1 b2e_k HeF1 HeK). vm_compute; reflexivity.
  - intro H. apply (exist_fair_fast_spec 3 isP_0 (conj_space b2e_F1 b2e_C2) b2e_k HeF12 HeK) in H.
    vm_compute in H; discriminate.
Qed.

(* --- Counterexample 2: B2 Univ_down fails (n=3, overlapping pure-N) --- *)
Definition b2u_F1 (x : Inst) : bool :=
  if x 0 then (x 1 || x 2) else Bool.eqb (x 1) (x 2).
Definition b2u_C2 (x : Inst) : bool := negb (x 1 && negb (x 2)).
Definition b2u_k  (x : Inst) : bool := negb (x 2).

Theorem ce_b2_univ_down_fails :
  depends_on 3 (fun i => negb (isP_0 i)) b2u_C2 /\
  UnivFair 3 isP_0 b2u_F1 b2u_k /\
  ~ UnivFair 3 isP_0 (conj_space b2u_F1 b2u_C2) b2u_k.
Proof.
  assert (HeF1 : ext_inst 3 b2u_F1) by (intros x y H; unfold b2u_F1; rewrite (H 0), (H 1), (H 2); try lia; reflexivity).
  assert (HeC2 : depends_on 3 (fun i => negb (isP_0 i)) b2u_C2)
    by (intros x y H; unfold b2u_C2; rewrite (H 1), (H 2); try (unfold isP_0; simpl; lia || reflexivity); reflexivity).
  assert (HeF12 : ext_inst 3 (conj_space b2u_F1 b2u_C2)) by (apply ext_conj_space; [exact HeF1 | apply (ext_of_depends_on 3 _ _ HeC2)]).
  assert (HeK : ext_inst 3 b2u_k) by (intros x y H; unfold b2u_k; rewrite (H 2); try lia; reflexivity).
  split; [exact HeC2 | split].
  - apply (univ_fair_fast_spec 3 isP_0 b2u_F1 b2u_k HeF1 HeK). vm_compute; reflexivity.
  - intro H. apply (univ_fair_fast_spec 3 isP_0 (conj_space b2u_F1 b2u_C2) b2u_k HeF12 HeK) in H.
    vm_compute in H; discriminate.
Qed.

(* --- Counterexample 3: B1 Exist_down fails (n=4, overlapping pure-P) --- *)
Definition b1e_F1 (x : Inst) : bool :=
  implb (x 0) (x 2) && implb (x 1) (x 3) && implb (x 2 && x 3) (x 0 || x 1).
Definition b1e_C2 (x : Inst) : bool := Bool.eqb (x 0) (x 1).
Definition b1e_k  (x : Inst) : bool := x 2 && x 3.

Theorem ce_b1_exist_down_fails :
  depends_on 4 isP_01 b1e_C2 /\
  ExistFair 4 isP_01 b1e_F1 b1e_k /\
  ~ ExistFair 4 isP_01 (conj_space b1e_F1 b1e_C2) b1e_k.
Proof.
  assert (HeF1 : ext_inst 4 b1e_F1) by (intros x y H; unfold b1e_F1; rewrite (H 0), (H 1), (H 2), (H 3); try lia; reflexivity).
  assert (HeC2 : depends_on 4 isP_01 b1e_C2)
    by (intros x y H; unfold b1e_C2; rewrite (H 0), (H 1); try (unfold isP_01; simpl; lia || reflexivity); reflexivity).
  assert (HeF12 : ext_inst 4 (conj_space b1e_F1 b1e_C2)) by (apply ext_conj_space; [exact HeF1 | apply (ext_of_depends_on 4 _ _ HeC2)]).
  assert (HeK : ext_inst 4 b1e_k) by (intros x y H; unfold b1e_k; rewrite (H 2), (H 3); try lia; reflexivity).
  split; [exact HeC2 | split].
  - apply (exist_fair_fast_spec 4 isP_01 b1e_F1 b1e_k HeF1 HeK). vm_compute; reflexivity.
  - intro H. apply (exist_fair_fast_spec 4 isP_01 (conj_space b1e_F1 b1e_C2) b1e_k HeF12 HeK) in H.
    vm_compute in H; discriminate.
Qed.

(* --- Counterexample 4: B1 Univ_down fails (n=4, overlapping pure-P) --- *)
Definition b1u_F1 (x : Inst) : bool :=
  if x 0 then negb (x 2) && Bool.eqb (x 1) (x 3)
  else negb (negb (x 1) && negb (x 2) && x 3).
Definition b1u_C2 (x : Inst) : bool := Bool.eqb (x 0) (x 1).
Definition b1u_k  (x : Inst) : bool := negb (x 2 && x 3).

Theorem ce_b1_univ_down_fails :
  depends_on 4 isP_01 b1u_C2 /\
  UnivFair 4 isP_01 b1u_F1 b1u_k /\
  ~ UnivFair 4 isP_01 (conj_space b1u_F1 b1u_C2) b1u_k.
Proof.
  assert (HeF1 : ext_inst 4 b1u_F1) by (intros x y H; unfold b1u_F1; rewrite (H 0), (H 1), (H 2), (H 3); try lia; reflexivity).
  assert (HeC2 : depends_on 4 isP_01 b1u_C2)
    by (intros x y H; unfold b1u_C2; rewrite (H 0), (H 1); try (unfold isP_01; simpl; lia || reflexivity); reflexivity).
  assert (HeF12 : ext_inst 4 (conj_space b1u_F1 b1u_C2)) by (apply ext_conj_space; [exact HeF1 | apply (ext_of_depends_on 4 _ _ HeC2)]).
  assert (HeK : ext_inst 4 b1u_k) by (intros x y H; unfold b1u_k; rewrite (H 2), (H 3); try lia; reflexivity).
  split; [exact HeC2 | split].
  - apply (univ_fair_fast_spec 4 isP_01 b1u_F1 b1u_k HeF1 HeK). vm_compute; reflexivity.
  - intro H. apply (univ_fair_fast_spec 4 isP_01 (conj_space b1u_F1 b1u_C2) b1u_k HeF12 HeK) in H.
    vm_compute in H; discriminate.
Qed.

(* --- Counterexample 5: C2 Exist_down fails (n=4, DISJOINT pure-N, |N2|=1) --- *)
Definition N2_3 (i : nat) : bool := i =? 3.
Definition c2e_F1 (x : Inst) : bool :=
  if x 0 then x 2 else Bool.eqb (x 1) (x 2).
Definition c2e_C2 (x : Inst) : bool := x 3.
Definition c2e_k  (x : Inst) : bool := x 2 && xorb (x 1) (x 3).

Theorem ce_c2_exist_down_fails :
  sub_le 4 N2_3 (fun i => negb (isP_0 i)) /\
  free_on 4 N2_3 c2e_F1 /\
  depends_on 4 N2_3 c2e_C2 /\
  ExistFair 4 isP_0 c2e_F1 c2e_k /\
  ~ ExistFair 4 isP_0 (conj_space c2e_F1 c2e_C2) c2e_k.
Proof.
  assert (HeF1 : ext_inst 4 c2e_F1) by (intros x y H; unfold c2e_F1; rewrite (H 0), (H 1), (H 2); try lia; reflexivity).
  assert (HeC2 : depends_on 4 N2_3 c2e_C2)
    by (intros x y H; unfold c2e_C2; apply H; [lia | reflexivity]).
  assert (HeF12 : ext_inst 4 (conj_space c2e_F1 c2e_C2)) by (apply ext_conj_space; [exact HeF1 | apply (ext_of_depends_on 4 _ _ HeC2)]).
  assert (HeK : ext_inst 4 c2e_k) by (intros x y H; unfold c2e_k; rewrite (H 1), (H 2), (H 3); try lia; reflexivity).
  split; [|split; [|split; [exact HeC2 | split]]].
  - intros i Hi H3. unfold N2_3 in H3. apply Nat.eqb_eq in H3. subst. reflexivity.
  - intros x y HF1x. unfold c2e_F1, splice, N2_3 in *. simpl. exact HF1x.
  - apply (exist_fair_fast_spec 4 isP_0 c2e_F1 c2e_k HeF1 HeK). vm_compute; reflexivity.
  - intro H. apply (exist_fair_fast_spec 4 isP_0 (conj_space c2e_F1 c2e_C2) c2e_k HeF12 HeK) in H.
    vm_compute in H; discriminate.
Qed.

(* --- Counterexample 6: C2 Univ_down fails (n=5, DISJOINT pure-N, |N2|=2) --- *)
Definition N2_34 (i : nat) : bool := (i =? 3) || (i =? 4).
Definition c2u_F1 (x : Inst) : bool := Bool.eqb (x 0) (x 1 && x 2).
Definition c2u_C2 (x : Inst) : bool := Bool.eqb (x 3) (x 4).
Definition c2u_k  (x : Inst) : bool :=
  (negb (x 3) && negb (x 4) && x 1) || (x 3 && x 4 && x 2).

Theorem ce_c2_univ_down_fails :
  sub_le 5 N2_34 (fun i => negb (isP_0 i)) /\
  free_on 5 N2_34 c2u_F1 /\
  depends_on 5 N2_34 c2u_C2 /\
  UnivFair 5 isP_0 c2u_F1 c2u_k /\
  ~ UnivFair 5 isP_0 (conj_space c2u_F1 c2u_C2) c2u_k.
Proof.
  assert (HeF1 : ext_inst 5 c2u_F1) by (intros x y H; unfold c2u_F1; rewrite (H 0), (H 1), (H 2); try lia; reflexivity).
  assert (HeC2 : depends_on 5 N2_34 c2u_C2)
    by (intros x y H; unfold c2u_C2; rewrite (H 3), (H 4); try (unfold N2_34; simpl; lia || reflexivity); reflexivity).
  assert (HeF12 : ext_inst 5 (conj_space c2u_F1 c2u_C2)) by (apply ext_conj_space; [exact HeF1 | apply (ext_of_depends_on 5 _ _ HeC2)]).
  assert (HeK : ext_inst 5 c2u_k) by (intros x y H; unfold c2u_k; rewrite (H 1), (H 2), (H 3), (H 4); try lia; reflexivity).
  split; [|split; [|split; [exact HeC2 | split]]].
  - intros i Hi H34. unfold N2_34 in H34. rewrite orb_true_iff, !Nat.eqb_eq in H34.
    destruct H34 as [->| ->]; reflexivity.
  - intros x y HF1x. unfold c2u_F1, splice, N2_34 in *. simpl. exact HF1x.
  - apply (univ_fair_fast_spec 5 isP_0 c2u_F1 c2u_k HeF1 HeK). vm_compute; reflexivity.
  - intro H. apply (univ_fair_fast_spec 5 isP_0 (conj_space c2u_F1 c2u_C2) c2u_k HeF12 HeK) in H.
    vm_compute in H; discriminate.
Qed.

(* ========================================================================= *)
(* Assumption Footprint Audit (ALL theorems must be Closed under global!)    *)
(* ========================================================================= *)

Print Assumptions a1_fair_down.
Print Assumptions a1_unfair_up.
Print Assumptions a2_fair_down.
Print Assumptions a2_fair_up.
Print Assumptions d_component_exact_pi_invariance.
Print Assumptions d_component_exist_invariance.
Print Assumptions d_component_univ_invariance.
Print Assumptions c1_unfair_up.
Print Assumptions c1_ftu_exact_pi_invariance.
Print Assumptions c1_exist_down.
Print Assumptions c1_univ_down.
Print Assumptions c2_singleton_fair_up.
Print Assumptions c2_singleton_unfair_up.
Print Assumptions c2_singleton_univ_down.
Print Assumptions ce_b1_exist_down_fails.
Print Assumptions ce_b1_univ_down_fails.
Print Assumptions ce_b2_exist_down_fails.
Print Assumptions ce_b2_univ_down_fails.
Print Assumptions ce_c2_exist_down_fails.
Print Assumptions ce_c2_univ_down_fails.
