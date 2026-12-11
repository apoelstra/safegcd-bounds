Require Import List ZArith QArith Qpower Lqa Lra Field Psatz.
Require Import hddivsteps_cert hddivsteps_data hddivsteps_w.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Section WMoreTransitions.

Variable H1_odd : forall x y, hull H1 x y ->
  hull H1 ((0*x+1*y)/s^1) (((-1#2)*x+(1#2)*y)/s^1).

Variable H1_neg1_even : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#2)*y)/s^3) (((-1#4)*x+(1#8)*y)/s^3).

Variable H1_neg1_odd : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#2)*y)/s^3) (((-1#4)*x+(3#8)*y)/s^3).

Variable H1_neg2_ee : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(1#32)*y)/s^5).

Variable H1_neg2_eo : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(5#32)*y)/s^5).

Variable H1_neg2_oe : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(3#32)*y)/s^5).

Variable H1_neg2_oo : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(7#32)*y)/s^5).

Variable H1_shear_plus : forall x y, hull H1 x y ->
  hull H1 (((1#2)*x+(1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2).

Variable H1_shear_minus : forall x y, hull H1 x y ->
  hull H1 (((1#2)*x+(-1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2).

Lemma two_s_nonzero : ~ 2*s == 0.
Proof.
  apply Qnot_eq_sym,Qlt_not_eq. pose proof s_pos; lra.
Qed.

Lemma W_even_nonneg_other : forall i x y, (0 <= i)%Z ->
  W i x y -> W (1+i) (x/s) (y/(2*s)).
Proof.
  intros i x y Hi HW. replace (1+i)%Z with (i+1)%Z by lia.
  assert (E1 : ((i =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (E2 : ((i =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (EL : ((i <? -2)%Z = false)) by (apply Z.ltb_ge; lia).
  assert (T1 : ((i+1 =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (T2 : ((i+1 =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (TL : ((i+1 <? -2)%Z = false)) by (apply Z.ltb_ge; lia).
  unfold W in HW |- *. rewrite E1,E2,EL in HW. rewrite T1,T2,TL.
  eapply (hull_proper H1 (x*s^i) (y*(2*s)^i)).
  - rewrite (Qpower_plus s i 1 s_nonzero), Qpower_1_r.
    set (S := s^i).
    assert (HS : ~ S == 0) by (unfold S; apply Qpower_not_0,s_nonzero).
    field; try assumption; repeat split; try assumption; try apply s_nonzero; try apply two_s_nonzero.
  - rewrite (Qpower_plus (2*s) i 1 two_s_nonzero), Qpower_1_r.
    set (T := (2*s)^i).
    assert (HT : ~ T == 0) by (unfold T; apply Qpower_not_0,two_s_nonzero).
    field; try assumption; repeat split; try assumption; try apply s_nonzero; try apply two_s_nonzero.
  - exact HW.
Qed.

Lemma W_odd_pos2 : forall x y,
  W 2 x y -> W (-2) (y/s) ((y-x)/(2*s)).
Proof.
  intros x y HW. cbn -[Qpower] in HW |- *.
  set (a := x*s^2). set (b := y*(2*s)^2).
  eapply (hull_proper H1 a b); unfold a,b.
  - rewrite s_three_two; try rewrite two_neg2.
    set (S2 := s^2). set (T2 := (2*s)^2).
    assert (HS2 : ~ S2 == 0) by (unfold S2; apply Qpower_not_0,s_nonzero).
    assert (HT2 : ~ T2 == 0) by (unfold T2; apply Qpower_not_0,two_s_nonzero).
    field; try assumption; repeat split; try assumption; try apply s_nonzero; try apply two_s_nonzero.
  - rewrite s_three_two; try rewrite two_neg2.
    set (S2 := s^2). set (T2 := (2*s)^2).
    assert (HS2 : ~ S2 == 0) by (unfold S2; apply Qpower_not_0,s_nonzero).
    assert (HT2 : ~ T2 == 0) by (unfold T2; apply Qpower_not_0,two_s_nonzero).
    unfold T2. rewrite (Qmult_power 2 s 2). change ((2:Q)^2) with 4.
    fold S2.
    field; try assumption; repeat split; try assumption; try apply s_nonzero; try apply two_s_nonzero.
  - exact HW.
Qed.

Lemma W_odd_gt2 : forall i x y, (2 < i)%Z ->
  W i x y -> W (-i) (y/s) ((y-x)/(2*s)).
Proof.
  intros i x y Hi HW.
  assert (E1 : ((i =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (E2 : ((i =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (EL : ((i <? -2)%Z = false)) by (apply Z.ltb_ge; lia).
  assert (T1 : ((-i =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (T2 : ((-i =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (TL : ((-i <? -2)%Z = true)) by (apply Z.ltb_lt; lia).
  unfold W in HW |- *. rewrite E1,E2,EL in HW. rewrite T1,T2,TL.
  replace (1-(-i))%Z with (i+1)%Z by lia.
  eapply (hull_proper H1 (x*s^i) (y*(2*s)^i)).
  - rewrite (Qpower_plus s i 1 s_nonzero), Qpower_1_r.
    set (S := s^i).
    assert (HS : ~ S == 0) by (unfold S; apply Qpower_not_0,s_nonzero).
    field; try assumption; repeat split; try assumption; try apply s_nonzero; try apply two_s_nonzero.
  - rewrite (Qpower_plus s i 1 s_nonzero), Qpower_1_r,
      Qpower_opp, (Qmult_power 2 s i).
    set (S := s^i). set (T := (2:Q)^i).
    assert (HS : ~ S == 0) by (unfold S; apply Qpower_not_0,s_nonzero).
    assert (HT : ~ T == 0) by (unfold T; apply Qpower_not_0,two_nonzero).
    field; try assumption; repeat split; try assumption; try apply s_nonzero; try apply two_s_nonzero.
  - exact HW.
Qed.

Lemma W_transition0 : forall i x y, W i x y ->
  W (1+i) (x/s) (y/(2*s)).
Proof.
  intros i x y HW.
  destruct (Z.eq_dec i (-1)) as [->|Hne1].
  { apply W_even_neg1; assumption. }
  destruct (Z.eq_dec i (-2)) as [->|Hne2].
  { apply W_even_neg2; assumption. }
  destruct (Z.eq_dec i (-3)) as [->|Hne3].
  { apply W_even_neg3; assumption. }
  destruct (Z.ltb i (-2)) eqn:Hneg.
  - apply Z.ltb_lt in Hneg.
    assert (Hm : (2 < -i-1)%Z) by lia.
    assert (HW' : W (-(-i-1)-1) x y).
    { replace (-(-i-1)-1)%Z with i by lia. exact HW. }
    assert (H := W_even_large_neg H1_shear_plus H1_shear_minus
      (-i-1) x y Hm HW').
    replace (-(-i-1)-1)%Z with i in H by lia.
    replace (-(-i-1))%Z with (1+i)%Z in H by lia.
    exact H.
  - apply Z.ltb_ge in Hneg.
    apply W_even_nonneg_other; try lia; assumption.
Qed.

Lemma W_transition1 : forall i x y, W i x y ->
  if (i <? 0)%Z then W (1+i) (x/s) ((y+x)/(2*s))
  else W (-i) (y/s) ((y-x)/(2*s)).
Proof.
  intros i x y HW. destruct (Z.ltb i 0) eqn:Hsign.
  - destruct (Z.eq_dec i (-1)) as [->|Hne1].
    { apply W_odd_neg1; assumption. }
    destruct (Z.eq_dec i (-2)) as [->|Hne2].
    { apply W_odd_neg2; assumption. }
    destruct (Z.eq_dec i (-3)) as [->|Hne3].
    { apply W_odd_neg3; assumption. }
    apply Z.ltb_lt in Hsign.
    assert (Hm : (2 < -i-1)%Z) by lia.
    assert (HW' : W (-(-i-1)-1) x y).
    { replace (-(-i-1)-1)%Z with i by lia. exact HW. }
    assert (H := W_odd_large_neg H1_shear_plus H1_shear_minus
      (-i-1) x y Hm HW').
    replace (-(-i-1)-1)%Z with i in H by lia.
    replace (-(-i-1))%Z with (1+i)%Z in H by lia.
    exact H.
  - destruct (Z.eq_dec i 0) as [->|Hne0].
    { apply W_odd_zero; assumption. }
    destruct (Z.eq_dec i 1) as [->|Hne1].
    { apply W_odd_pos1; assumption. }
    destruct (Z.eq_dec i 2) as [->|Hne2].
    { apply W_odd_pos2; assumption. }
    apply Z.ltb_ge in Hsign. apply W_odd_gt2; try lia; assumption.
Qed.

End WMoreTransitions.
