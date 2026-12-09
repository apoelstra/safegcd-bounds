Require Import ZArith QArith Qpower Lra Field hddivsteps_cert hddivsteps_data hddivsteps_checks.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Lemma initial_sound : forall x y, hull initial_hull x y ->
  hull H1 ((2753#4096)*x) ((2753#4096)*y).
Proof.
  intros x y H.
  assert (Hc := checked_hull_sound s initial_exponent
    initial_matrix initial_hull H1 initial_certificates
    s_pos initial_checked x y H).
  cbn [transform initial_matrix initial_exponent] in Hc.
  eapply (hull_proper H1
    (((2753#4096)*x+0*y)/s^(0:Z)) ((0*x+(2753#4096)*y)/s^(0:Z))).
  - unfold Qdiv. rewrite Qpower_0_r.
    repeat rewrite Qmult_0_r; repeat rewrite Qmult_0_l;
    repeat rewrite Qplus_0_r; repeat rewrite Qplus_0_l;
    repeat rewrite Qinv_1; repeat rewrite Qmult_1_r; repeat rewrite Qmult_1_l; reflexivity.
  - unfold Qdiv. rewrite Qpower_0_r.
    repeat rewrite Qmult_0_r; repeat rewrite Qmult_0_l;
    repeat rewrite Qplus_0_r; repeat rewrite Qplus_0_l;
    repeat rewrite Qinv_1; repeat rewrite Qmult_1_r; repeat rewrite Qmult_1_l; reflexivity.
  - exact Hc.
Qed.

Lemma outer_sound : forall x y, hull H1 x y ->
  hull Houter x y.
Proof.
  intros x y H.
  assert (Hc := checked_hull_sound s outer_exponent
    outer_matrix H1 Houter outer_certificates
    s_pos outer_checked x y H).
  cbn [transform outer_matrix outer_exponent] in Hc.
  eapply (hull_proper Houter
    ((1*x+0*y)/s^(0:Z)) ((0*x+1*y)/s^(0:Z))).
  - unfold Qdiv. rewrite Qpower_0_r.
    repeat rewrite Qmult_0_r; repeat rewrite Qmult_0_l;
    repeat rewrite Qplus_0_r; repeat rewrite Qplus_0_l;
    repeat rewrite Qinv_1; repeat rewrite Qmult_1_r; repeat rewrite Qmult_1_l; reflexivity.
  - unfold Qdiv. rewrite Qpower_0_r.
    repeat rewrite Qmult_0_r; repeat rewrite Qmult_0_l;
    repeat rewrite Qplus_0_r; repeat rewrite Qplus_0_l;
    repeat rewrite Qinv_1; repeat rewrite Qmult_1_r; repeat rewrite Qmult_1_l; reflexivity.
  - exact Hc.
Qed.

Lemma h1_odd_sound : forall x y, hull H1 x y ->
  hull H1 (((0 # 1)%Q*x+(1 # 1)%Q*y)/s^1) (((-1 # 2)%Q*x+(1 # 2)%Q*y)/s^1).
Proof.
  intros x y H. exact (checked_hull_sound s h1_odd_exponent
    h1_odd_matrix H1 H1 h1_odd_certificates
    s_pos h1_odd_checked x y H).
Qed.

Lemma h1_neg1_even_sound : forall x y, hull H1 x y ->
  hull H1 (((0 # 1)%Q*x+(1 # 2)%Q*y)/s^3) (((-1 # 4)%Q*x+(1 # 8)%Q*y)/s^3).
Proof.
  intros x y H. exact (checked_hull_sound s h1_neg1_even_exponent
    h1_neg1_even_matrix H1 H1 h1_neg1_even_certificates
    s_pos h1_neg1_even_checked x y H).
Qed.

Lemma h1_neg1_odd_sound : forall x y, hull H1 x y ->
  hull H1 (((0 # 1)%Q*x+(1 # 2)%Q*y)/s^3) (((-1 # 4)%Q*x+(3 # 8)%Q*y)/s^3).
Proof.
  intros x y H. exact (checked_hull_sound s h1_neg1_odd_exponent
    h1_neg1_odd_matrix H1 H1 h1_neg1_odd_certificates
    s_pos h1_neg1_odd_checked x y H).
Qed.

Lemma h1_neg2_ee_sound : forall x y, hull H1 x y ->
  hull H1 (((0 # 1)%Q*x+(1 # 4)%Q*y)/s^5) (((-1 # 8)%Q*x+(1 # 32)%Q*y)/s^5).
Proof.
  intros x y H. exact (checked_hull_sound s h1_neg2_ee_exponent
    h1_neg2_ee_matrix H1 H1 h1_neg2_ee_certificates
    s_pos h1_neg2_ee_checked x y H).
Qed.

Lemma h1_neg2_eo_sound : forall x y, hull H1 x y ->
  hull H1 (((0 # 1)%Q*x+(1 # 4)%Q*y)/s^5) (((-1 # 8)%Q*x+(5 # 32)%Q*y)/s^5).
Proof.
  intros x y H. exact (checked_hull_sound s h1_neg2_eo_exponent
    h1_neg2_eo_matrix H1 H1 h1_neg2_eo_certificates
    s_pos h1_neg2_eo_checked x y H).
Qed.

Lemma h1_neg2_oe_sound : forall x y, hull H1 x y ->
  hull H1 (((0 # 1)%Q*x+(1 # 4)%Q*y)/s^5) (((-1 # 8)%Q*x+(3 # 32)%Q*y)/s^5).
Proof.
  intros x y H. exact (checked_hull_sound s h1_neg2_oe_exponent
    h1_neg2_oe_matrix H1 H1 h1_neg2_oe_certificates
    s_pos h1_neg2_oe_checked x y H).
Qed.

Lemma h1_neg2_oo_sound : forall x y, hull H1 x y ->
  hull H1 (((0 # 1)%Q*x+(1 # 4)%Q*y)/s^5) (((-1 # 8)%Q*x+(7 # 32)%Q*y)/s^5).
Proof.
  intros x y H. exact (checked_hull_sound s h1_neg2_oo_exponent
    h1_neg2_oo_matrix H1 H1 h1_neg2_oo_certificates
    s_pos h1_neg2_oo_checked x y H).
Qed.

Lemma h1_shear_plus_sound : forall x y, hull H1 x y ->
  hull H1 (((1 # 2)%Q*x+(1 # 16)%Q*y)/s^2) (((0 # 1)%Q*x+(1 # 2)%Q*y)/s^2).
Proof.
  intros x y H. exact (checked_hull_sound s h1_shear_plus_exponent
    h1_shear_plus_matrix H1 H1 h1_shear_plus_certificates
    s_pos h1_shear_plus_checked x y H).
Qed.

Lemma h1_shear_minus_sound : forall x y, hull H1 x y ->
  hull H1 (((1 # 2)%Q*x+(-1 # 16)%Q*y)/s^2) (((0 # 1)%Q*x+(1 # 2)%Q*y)/s^2).
Proof.
  intros x y H. exact (checked_hull_sound s h1_shear_minus_exponent
    h1_shear_minus_matrix H1 H1 h1_shear_minus_certificates
    s_pos h1_shear_minus_checked x y H).
Qed.
