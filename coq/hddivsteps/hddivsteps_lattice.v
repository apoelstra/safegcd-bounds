Require Import List ZArith QArith Qpower Lqa Lra Field Psatz.
Require Import hddivsteps_cert hddivsteps_data hddivsteps_w hddivsteps_instances.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Definition C : Q := 3047#2048.

Lemma C_pos : 0 < C.
Proof. vm_compute; reflexivity. Qed.

Lemma C_nonzero : ~ C == 0.
Proof. apply Qnot_eq_sym,Qlt_not_eq; exact C_pos. Qed.

Lemma Q_unscale_C : forall a b c x y,
  a*(x/C)+b*(y/C) <= c -> a*x+b*y <= c*C.
Proof.
  intros a b c x y H.
  assert (Hm := Qmult_le_compat_r _ _ _ H (Qlt_le_weak _ _ C_pos)).
  assert (E : (a*(x/C)+b*(y/C))*C == a*x+b*y).
  { field. apply C_nonzero. }
  rewrite E in Hm. exact Hm.
Qed.

Lemma Q_facet_square : forall a b c x y,
  a*(x*s*s)+b*(y*(2*s)*s) <= c*C ->
  (a*s*s)*x+(2*b*s*s)*y <= c*C.
Proof.
  intros a b c x y H.
  assert (E : a*(x*s*s)+b*(y*(2*s)*s) ==
    (a*s*s)*x+(2*b*s*s)*y) by ring.
  rewrite E in H. exact H.
Qed.

Lemma hull_nth_error : forall h n i x y,
  nth_error h n = Some i -> hull h x y -> satisfies i x y.
Proof.
  intros h n i x y Hn H. unfold hull in H. rewrite Forall_forall in H.
  apply H, nth_error_In with (l:=h)(n:=n); exact Hn.
Qed.

Lemma Houter_y : forall x y, hull Houter x y ->
  (inject_Z (-512)*y <= inject_Z 379) /\ (inject_Z 512*y <= inject_Z 379).
Proof.
  intros x y H. unfold Houter,hull in H.
  inversion H as [|? ? Hneg Hrest1]; subst.
  inversion Hrest1 as [|? ? Hx1 Hrest2]; subst.
  inversion Hrest2 as [|? ? Hpos Hrest3]; subst.
  unfold satisfies in Hneg,Hpos. cbn in Hneg,Hpos.
  rewrite ?Qmult_0_l, ?Qplus_0_l in Hneg,Hpos.
  split; assumption.
Qed.

Lemma shrink_C : forall X Y t, 0 < t -> t <= C ->
  hull H1 (X/t) (Y/t) ->
  hull H1 (X/C) (Y/C).
Proof.
  intros X Y t Ht Htc H.
  set (l := t/C).
  assert (Hl0 : 0 <= l).
  { unfold l. apply Qle_shift_div_l; [exact C_pos|lra]. }
  assert (Hl1 : l <= 1).
  { unfold l. apply Qle_shift_div_r; [exact C_pos|lra]. }
  assert (Hsh := hull_shrink H1 _ _ l H1_zero_ok_w H Hl0 Hl1).
  eapply (hull_proper H1 (l*(X/t)) (l*(Y/t))); [| | exact Hsh];
    unfold l; field; repeat split; try apply C_nonzero;
    apply Qnot_eq_sym,Qlt_not_eq; exact Ht.
Qed.

Lemma Q_upper : forall a b c x, 0 < a -> a*x+b <= c -> x <= (c-b)/a.
Proof.
  intros a b c x Ha H.
  assert (Hlin : a*x <= c-b).
  { assert (E1 : b+a*x == a*x+b) by ring.
    assert (E2 : c-b+b == c) by ring.
    assert (Htmp : a*x+b <= c-b+b) by (rewrite E2; exact H).
    exact (proj1 (Qplus_le_l (a*x) (c-b) b) Htmp). }
  apply (proj1 (Qmult_le_r x ((c-b)/a) a Ha)).
  assert (E : ((c-b)/a)*a == c-b).
  { field. apply Qnot_eq_sym,Qlt_not_eq; exact Ha. }
  rewrite E,Qmult_comm. exact Hlin.
Qed.

Lemma Q_lower : forall a b c x, a < 0 -> a*x+b <= c -> (c-b)/a <= x.
Proof.
  intros a b c x Ha H.
  assert (Ho := Qopp_le_compat _ _ H).
  assert (Hlin : -c+b <= -a*x).
  { assert (E1 : b+-c == -c+b) by ring.
    assert (E2 : -(a*x+b)+b == -a*x) by ring.
    assert (Htmp : -c+b <= -(a*x+b)+b) by
      (exact (Qplus_le_compat _ _ _ _ Ho (Qle_refl b))).
    rewrite E2 in Htmp. exact Htmp. }
  assert (Hneg : 0 < -a) by lra.
  apply (proj1 (Qmult_le_r _ _ _ Hneg)).
  assert (E : ((c-b)/a)*(-a) == -c+b).
  { field. apply Qlt_not_eq; exact Ha. }
  rewrite E,Qmult_comm. exact Hlin.
Qed.

Lemma Houter_x : forall x y, hull Houter x y ->
  inject_Z 8192*x <= inject_Z 8193 /\ inject_Z (-8192)*x <= inject_Z 8193.
Proof.
  intros x y H.
  assert (Hx1 := hull_nth_error Houter 1
    (Ineq 8192 0 8193) x y (ltac:(vm_compute; reflexivity)) H).
  assert (Hx3 := hull_nth_error Houter 3
    (Ineq (-8192) 0 8193) x y (ltac:(vm_compute; reflexivity)) H).
  unfold satisfies in Hx1,Hx3. cbn in Hx1,Hx3.
  rewrite ?Qmult_0_l, ?Qplus_0_r in Hx1,Hx3.
  split; assumption.
Qed.

Lemma shrink_C_s : forall X Y t, 0 < t -> t*s <= C ->
  hull H1 (X/t) (Y/t) ->
  hull H1 (X*s/C) (Y*s/C).
Proof.
  intros X Y t Ht Htc H.
  set (l := t*s/C).
  assert (Hsp : 0 < s) by exact s_pos.
  assert (Hl0 : 0 <= l).
  { unfold l. apply Qle_shift_div_l; [exact C_pos|].
    assert (0 < t*s) by (apply Qmult_lt_0_compat; assumption). lra. }
  assert (Hl1 : l <= 1).
  { unfold l. apply Qle_shift_div_r; [exact C_pos|lra]. }
  assert (Hsh := hull_shrink H1 _ _ l H1_zero_ok_w H Hl0 Hl1).
  eapply (hull_proper H1 (l*(X/t)) (l*(Y/t))); [| | exact Hsh];
    unfold l; field; repeat split; try apply C_nonzero;
    try apply s_nonzero; apply Qnot_eq_sym,Qlt_not_eq; exact Ht.
Qed.

Lemma lattice_zero : forall x y t, 0 < t -> y <> 0%Z ->
  W 0 (inject_Z x/t) (inject_Z y/t) -> C < t*s^0.
Proof.
  intros x y t Ht Hy HW.
  cbn -[Qpower] in HW.
  assert (H0 : hull H1 (inject_Z x/t) (inject_Z y/t)).
  { eapply (hull_proper H1
      (inject_Z x/t*s^0) (inject_Z y/t*(2*s)^0)); [| | exact HW];
      rewrite Qpower_0_r; ring. }
  destruct (Qlt_le_dec C (t*s^0)) as [H|H]; [exact H|].
  rewrite Qpower_0_r,Qmult_1_r in H.
  assert (Hs := shrink_C _ _ _ Ht H H0).
  assert (Ho := outer_sound _ _ Hs). apply Houter_y in Ho.
  destruct Ho as [Ho1 Ho2].
  assert (Ho1m := Qmult_le_compat_r _ _ _ Ho1 (Qlt_le_weak _ _ C_pos)).
  assert (Ho2m := Qmult_le_compat_r _ _ _ Ho2 (Qlt_le_weak _ _ C_pos)).
  assert (Hcancel : forall a z, a*(z/C)*C == a*z).
  { intros a z. field; apply C_nonzero. }
  rewrite Hcancel in Ho1m,Ho2m.
  unfold C,s in Ho1m,Ho2m; try unfold s in Ho1m,Ho2m.
  assert (Hyl : (-2 < y)%Z).
  { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
  assert (Hyu : (y < 2)%Z).
  { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
  assert (Hy' : (y = -1 \/ y = 0 \/ y = 1)%Z) by lia.
  destruct Hy' as [Hy0|[Hy1|Hy2]]; subst y; [|contradiction|].
  - assert (H8 := hull_nth_error H1 8
      (Ineq (-7733248) (-11943936) 13225515) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    assert (H18 := hull_nth_error H1 18
      (Ineq (50659328) (-175046656) 111549985) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    unfold satisfies in H8,H18. cbn in H8,H18.
    assert (H8m := Q_unscale_C _ _ _ _ _ H8).
    assert (H18m := Q_unscale_C _ _ _ _ _ H18).
    unfold C,s in H8m,H18m.
    assert (Hxl : (-1 < x)%Z).
    { rewrite Zlt_Qlt. clear -H8m H18m. unfold inject_Z in *; cbn; lra. }
    assert (Hxu : (x < 0)%Z).
    { rewrite Zlt_Qlt. clear -H8m H18m. unfold inject_Z in *; cbn; lra. }
    lia.
  - assert (H54 := hull_nth_error H1 54
      (Ineq (-50659328) (175046656) 111549985) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    assert (H44 := hull_nth_error H1 44
      (Ineq (7733248) (11943936) 13225515) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    unfold satisfies in H54,H44. cbn in H54,H44.
    assert (H54m := Q_unscale_C _ _ _ _ _ H54).
    assert (H44m := Q_unscale_C _ _ _ _ _ H44).
    unfold C,s in H54m,H44m.
    assert (Hxl : (0 < x)%Z).
    { rewrite Zlt_Qlt. clear -H54m H44m. unfold inject_Z in *; cbn; lra. }
    assert (Hxu : (x < 1)%Z).
    { rewrite Zlt_Qlt. clear -H54m H44m. unfold inject_Z in *; cbn; lra. }
    lia.
Qed.

Lemma lattice_one : forall x y t, 0 < t -> y <> 0%Z ->
  W 1 (inject_Z x/t) (inject_Z y/t) -> C < t*s^1.
Proof.
  intros x y t Ht Hy HW.
  cbn -[Qpower] in HW.
  destruct (Qlt_le_dec C (t*s^1)) as [H|H]; [exact H|].
  assert (Hs0 : hull H1
    (inject_Z x*s/t) (inject_Z y*(2*s)/t)).
  { eapply (hull_proper H1
      (inject_Z x/t*s^1) (inject_Z y/t*(2*s)^1)).
  - rewrite Qpower_1_r. unfold Qdiv; ring.
  - rewrite Qpower_1_r. unfold Qdiv; ring.
  - exact HW. }
  rewrite Qpower_1_r in H.
  assert (Hs := shrink_C_s _ _ _ Ht H Hs0).
  assert (Ho := outer_sound _ _ Hs). apply Houter_y in Ho.
  destruct Ho as [Ho1 Ho2].
  assert (Ho1m := Qmult_le_compat_r _ _ _ Ho1 (Qlt_le_weak _ _ C_pos)).
  assert (Ho2m := Qmult_le_compat_r _ _ _ Ho2 (Qlt_le_weak _ _ C_pos)).
  assert (Hcancel : forall a z, a*(z/C)*C == a*z).
  { intros a z. field; apply C_nonzero. }
  rewrite Hcancel in Ho1m,Ho2m.
  unfold C,s in Ho1m,Ho2m; try unfold s in Ho1m,Ho2m.
  assert (Hyl : (-2 < y)%Z).
  { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
  assert (Hyu : (y < 2)%Z).
  { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
  assert (Hy' : (y = -1 \/ y = 0 \/ y = 1)%Z) by lia.
  destruct Hy' as [Hy0|[Hy1|Hy2]]; subst y; [|contradiction|].
  - assert (H11 := hull_nth_error H1 11
      (Ineq (-2211840) (-9404416) 8039969) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    assert (H14 := hull_nth_error H1 14
      (Ineq (11730944) (-156696576) 110400449) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    unfold satisfies in H11,H14. cbn in H11,H14.
    assert (H11m := Q_unscale_C _ _ _ _ _ H11).
    assert (H14m := Q_unscale_C _ _ _ _ _ H14).
    assert (H11n := Q_facet_square _ _ _ _ _ H11m).
    assert (H14n := Q_facet_square _ _ _ _ _ H14m).
    unfold C,s in H11n,H14n.
    assert (Hxl : (-2 < x)%Z).
    { rewrite Zlt_Qlt. clear -H11n H14n. unfold inject_Z in *; cbn; lra. }
    assert (Hxu : (x < -1)%Z).
    { rewrite Zlt_Qlt. clear -H11n H14n. unfold inject_Z in *; cbn; lra. }
    lia.
  - assert (H50 := hull_nth_error H1 50
      (Ineq (-11730944) (156696576) 110400449) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    assert (H47 := hull_nth_error H1 47
      (Ineq (2211840) (9404416) 8039969) _ _ (ltac:(vm_compute; reflexivity)) Hs).
    unfold satisfies in H50,H47. cbn in H50,H47.
    assert (H50m := Q_unscale_C _ _ _ _ _ H50).
    assert (H47m := Q_unscale_C _ _ _ _ _ H47).
    assert (H50n := Q_facet_square _ _ _ _ _ H50m).
    assert (H47n := Q_facet_square _ _ _ _ _ H47m).
    unfold C,s in H50n,H47n.
    assert (Hxl : (1 < x)%Z).
    { rewrite Zlt_Qlt. clear -H50n H47n. unfold inject_Z in *; cbn; lra. }
    assert (Hxu : (x < 2)%Z).
    { rewrite Zlt_Qlt. clear -H50n H47n. unfold inject_Z in *; cbn; lra. }
    lia.
Qed.

Lemma lattice_big_aux : forall c i x y t,
  (32#33) <= c -> (2 <= i)%Z -> 0 < t -> y <> 0%Z ->
  hull H1 (c*(inject_Z x/t)*s^i)
    (c*(inject_Z y/t)*(2*s)^i) ->
  C < t*s^i.
Proof.
  intros c i x y t Hc Hi Ht Hy H.
  destruct (Qlt_le_dec C (t*s^i)) as [Hgt|Hle]; [exact Hgt|].
  exfalso.
  set (q := 2*s^2).
  set (l := t*s^i/C).
  assert (Hsp : 0 < s^i) by (apply Qpower_0_lt; exact s_pos).
  assert (Hl0 : 0 <= l).
  { unfold l. apply Qle_shift_div_l; [exact C_pos|].
    assert (0 < t*s^i) by (apply Qmult_lt_0_compat; assumption). lra. }
  assert (Hl1 : l <= 1).
  { unfold l. apply Qle_shift_div_r; [exact C_pos|lra]. }
  assert (Hsh := hull_shrink H1 _ _ l H1_zero_ok_w H Hl0 Hl1).
  assert (Hpow : (2*s)^i*s^i == q^i).
  { assert (E : (2*s)*s == 2*s^2).
    { rewrite s_two. ring. }
    unfold q. rewrite <- (Qmult_power (2*s) s i), E. reflexivity. }
  assert (HY : l*(c*(inject_Z y/t)*(2*s)^i) == c*inject_Z y*q^i/C).
  { unfold l. rewrite <- Hpow. set (T := s^i).
    field; repeat split; try apply C_nonzero;
    apply Qnot_eq_sym,Qlt_not_eq; exact Ht. }
  assert (Hnorm := hull_proper H1
    (l*(c*(inject_Z x/t)*s^i))
    (l*(c*(inject_Z y/t)*(2*s)^i))
    (l*(c*(inject_Z x/t)*s^i))
    (c*inject_Z y*q^i/C)
    (Qeq_refl _) HY Hsh).
  assert (Ho := outer_sound _ _ Hnorm). apply Houter_y in Ho.
  destruct Ho as [Ho1 Ho2].
  assert (Ho1m := Qmult_le_compat_r _ _ _ Ho1 (Qlt_le_weak _ _ C_pos)).
  assert (Ho2m := Qmult_le_compat_r _ _ _ Ho2 (Qlt_le_weak _ _ C_pos)).
  assert (Hcancel : forall a z, a*(z/C)*C == a*z).
  { intros a z. field; apply C_nonzero. }
  rewrite Hcancel in Ho1m,Ho2m.
  assert (Hq1 : 1 <= q) by (unfold q,s,Qle; cbn; lia).
  assert (Hpowle : q^2 <= q^i) by (apply Qpower_le_compat_l; assumption).
  assert (Hq2 : 0 <= q^2) by (apply Qpower_0_le; lra).
  assert (Hconst : 379 < 512*c*q^2/C).
  { apply Qlt_shift_div_l; [exact C_pos|].
    assert (Hconst0 : 379*C < (32#33)*(512*q^2)).
    { vm_compute. reflexivity. }
    assert (Hk0 : 0 <= 512*q^2).
    { assert (0 <= q^2) by (apply Qpower_0_le; lra). nra. }
    assert (Hmul := Qmult_le_compat_r _ _ _ Hc Hk0).
    assert (E : c*(512*q^2) == 512*c*q^2) by ring.
    rewrite E in Hmul. eapply Qlt_le_trans; eauto. }
  assert (HconstC : 379*C < 512*c*q^2).
  { assert (Hm := Qmult_lt_compat_r _ _ _ C_pos Hconst).
    assert (E : (512*c*q^2/C)*C == 512*c*q^2).
    { field. apply C_nonzero. }
    rewrite E in Hm. exact Hm. }
  assert (Hc0 : 0 <= 512*c) by lra.
  assert (H01 : 0 <= (1:Q)) by lra.
  destruct (Z.lt_trichotomy y 0) as [Hyneg|[Hy0|Hypos]]; [ |contradiction|].
  - assert (Hy1 : 1 <= inject_Z (-y)).
    { change (inject_Z 1 <= inject_Z (-y)). rewrite <- Zle_Qle. lia. }
    assert (Hmul := Qmult_le_compat_nonneg 1 (inject_Z (-y)) (q^2) (q^i)
      (conj H01 Hy1) (conj Hq2 Hpowle)).
    assert (Hmulc := Qmult_le_compat_r _ _ _ Hmul Hc0).
    rewrite inject_Z_opp in Hmulc.
    assert (E1 : (1*q^2)*(512*c) == 512*c*q^2) by ring.
    assert (E2 : ((-inject_Z y)*q^i)*(512*c) == -512*(c*inject_Z y*q^i)) by ring.
    rewrite E1,E2 in Hmulc.
    change (-512*(c*inject_Z y*q^i) <= 379*C) in Ho1m.
    apply (Qlt_irrefl (379*C)).
    eapply Qlt_le_trans; [exact HconstC|].
    eapply Qle_trans; [exact Hmulc|exact Ho1m].
  - assert (Hy1 : 1 <= inject_Z y).
    { change (inject_Z 1 <= inject_Z y). rewrite <- Zle_Qle. lia. }
    assert (Hmul := Qmult_le_compat_nonneg 1 (inject_Z y) (q^2) (q^i)
      (conj H01 Hy1) (conj Hq2 Hpowle)).
    assert (Hmulc := Qmult_le_compat_r _ _ _ Hmul Hc0).
    assert (E1 : (1*q^2)*(512*c) == 512*c*q^2) by ring.
    assert (E2 : (inject_Z y*q^i)*(512*c) == 512*(c*inject_Z y*q^i)) by ring.
    rewrite E1,E2 in Hmulc.
    change (512*(c*inject_Z y*q^i) <= 379*C) in Ho2m.
    apply (Qlt_irrefl (379*C)).
    eapply Qlt_le_trans; [exact HconstC|].
    eapply Qle_trans; [exact Hmulc|exact Ho2m].
Qed.

Lemma lattice_big2 : forall x y t, 0 < t -> y <> 0%Z ->
  W 2 (inject_Z x/t) (inject_Z y/t) -> C < t*s^2.
Proof.
  intros x y t Ht Hy HW. cbn -[Qpower] in HW.
  apply (lattice_big_aux 1 2 x y t).
  - lra.
  - lia.
  - exact Ht.
  - exact Hy.
  - eapply hull_proper; [| | exact HW]; ring.
Qed.

Lemma lattice_big_gt2 : forall i x y t, (2 < i)%Z -> 0 < t -> y <> 0%Z ->
  W i (inject_Z x/t) (inject_Z y/t) -> C < t*s^i.
Proof.
  intros i x y t Hi Ht Hy HW.
  unfold W in HW.
  assert (E1 : (i =? -1)%Z = false) by (apply Z.eqb_neq; lia).
  assert (E2 : (i =? -2)%Z = false) by (apply Z.eqb_neq; lia).
  assert (EL : (i <? -2)%Z = false) by (apply Z.ltb_ge; lia).
  rewrite E1,E2,EL in HW.
  apply (lattice_big_aux 1 i x y t).
  - lra.
  - lia.
  - exact Ht.
  - exact Hy.
  - eapply hull_proper; [| | exact HW]; ring.
Qed.

Lemma lattice : forall i x y t, (0 <= i)%Z -> 0 < t -> y <> 0%Z ->
  W i (inject_Z x/t) (inject_Z y/t) -> C < t*s^i.
Proof.
  intros i x y t Hi Ht Hy HW.
  destruct (Z.eq_dec i 0) as [->|H0].
  { apply (lattice_zero x y t); assumption. }
  destruct (Z.eq_dec i 1) as [->|H1].
  { apply (lattice_one x y t); assumption. }
  destruct (Z.eq_dec i 2) as [->|H2].
  { apply (lattice_big2 x y t); assumption. }
  apply (lattice_big_gt2 i x y t); try lia; assumption.
Qed.
