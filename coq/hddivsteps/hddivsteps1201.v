Require Import ZArith.
Require Import hddivsteps_def hddivsteps hddivsteps_power.

Lemma hddivsteps1201_zero : forall f g,
  Z.Odd f ->
  (f <= 2^521)%Z ->
  (0 <= g <= f)%Z ->
  hddivsteps.g (Nat.iter 1201 hddivsteps.step (hddivsteps.init f g)) = 0%Z.
Proof.
  intros f g Hf HM Hg.
  refine (proj1 (hddivsteps_gcd_bits f g 521 1201 Hf Hg HM _)).
  apply Nat.leb_le.
  vm_compute. reflexivity.
Qed.
