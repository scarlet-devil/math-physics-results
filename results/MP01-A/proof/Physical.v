(* At beta=1, restore units to the real amplitudes of the purely
   imaginary Matsubara samples.  Physical is the module of this file. *)
Require Import Model Lattice Signed Witness.
From Coq Require Import FunctionalExtensionality.
Open Scope R_scope.

Definition T : R := PI * sqrt mass.
Definition U : R := PI^2 / sqrt 300.
Definition omega (i : nat) := PI * x i.
Definition self (f : nat -> R) (i : nat) := PI * f i / x i.
Definition bath (f : nat -> R) (i : nat) := T^2 / (omega i + self f i).
Definition green (f : nat -> R) (i : nat) := 1 / (omega i + self f i + bath f i).
Definition weiss (f : nat -> R) (i : nat) := 1 / (omega i + bath f i).

Lemma T_pos : 0 < T.
Proof.
  unfold T. apply Rmult_lt_0_compat; [exact PI_RGT_0 |].
  apply sqrt_lt_R0. unfold mass. lra.
Qed.

Lemma U_pos : 0 < U.
Proof.
  unfold U. apply Rdiv_lt_0_compat; [apply pow_lt; exact PI_RGT_0 |].
  apply sqrt_lt_R0. lra.
Qed.

Lemma T_square : T^2 = PI^2 * mass.
Proof.
  unfold T. replace ((PI * sqrt mass)^2) with
    (PI^2 * (sqrt mass * sqrt mass)) by ring.
  rewrite sqrt_sqrt by (unfold mass; lra). reflexivity.
Qed.

Lemma U_square : U^2 = PI^4 / 300.
Proof.
  unfold U. replace ((PI^2 / sqrt 300)^2) with
    (PI^4 / (sqrt 300 * sqrt 300))
    by (field; pose proof (sqrt_lt_R0 300 ltac:(lra)); lra).
  rewrite sqrt_sqrt by lra. reflexivity.
Qed.

Lemma self_scaled f i : self f i = PI * Witness3.s (x i) (f i).
Proof. unfold self, Witness3.s. rewrite Rmult_div_assoc. reflexivity. Qed.

Local Lemma norm_pos f i : nn f ->
  0 < x i + Witness3.s (x i) (f i).
Proof.
  intro F. pose proof (xp i) as X.
  assert (0 <= Witness3.s (x i) (f i)).
  { unfold Witness3.s, Rdiv. apply Rmult_le_pos; [exact (F i)|].
    apply Rlt_le, Rinv_0_lt_compat. assumption. }
  lra.
Qed.

Local Lemma d_pos f i : nn f -> 0 < Witness3.d mass (x i) (f i).
Proof.
  intro F. unfold Witness3.d. apply Rdiv_lt_0_compat.
  - unfold mass. lra.
  - exact (norm_pos f i F).
Qed.

Lemma bath_scaled f i : nn f ->
  bath f i = PI * Witness3.d mass (x i) (f i).
Proof.
  intro F. unfold bath, omega, Witness3.d.
  rewrite T_square, self_scaled, <- Rmult_plus_distr_l.
  pose proof (norm_pos f i F). pose proof PI_neq0. field. split; lra.
Qed.

(* The reciprocal Green function has the units of a frequency.  The
   Green function itself carries one inverse power of PI. *)
Lemma green_scaled f i : nn f ->
  green f i = Witness3.g mass (x i) (f i) / PI.
Proof.
  intro F. unfold green, omega, Witness3.g.
  rewrite self_scaled, (bath_scaled f i F), <- !Rmult_plus_distr_l.
  pose proof (norm_pos f i F). pose proof (d_pos f i F).
  pose proof PI_neq0. field. split; lra.
Qed.

Lemma weiss_scaled f i : nn f -> weiss f i = A f i / PI.
Proof.
  intro F. unfold weiss, omega.
  rewrite (bath_scaled f i F), <- Rmult_plus_distr_l.
  pose proof (xp i) as X. pose proof PI_neq0 as P.
  pose proof (d_pos f i F) as D.
  replace (1 / (PI * (x i + Witness3.d mass (x i) (f i)))) with
      (1 / (x i + Witness3.d mass (x i) (f i)) / PI)
    by (field; split; lra).
  apply Rdiv_eq_compat_r. unfold A, B, E, Witness3.d, Witness3.s.
  specialize (F i). unfold mass. field. repeat split; nra.
Qed.

Lemma prefix_scaled m f : nn f ->
  oddcut m (weiss f) = (fun z => / PI * oddcut m (A f) z).
Proof.
  intro F. apply functional_extensionality. intro z.
  unfold oddcut, cap. destruct (lt_dec (idx z) m).
  - rewrite (weiss_scaled f _ F). destruct Z_lt_dec; unfold Rdiv; ring.
  - destruct Z_lt_dec; ring.
Qed.

Local Lemma cube_scale c a z : finite a ->
  let b := (fun i => c * a i) in
  cv b (cv b b) z = c^3 * cv a (cv a a) z.
Proof.
  intros F b. assert (B : finite b) by (apply finite_scale; exact F).
  assert (D : cv b b = (fun i => c^2 * cv a a i)).
  { apply functional_extensionality. intro i.
    unfold b in *. rewrite (cv_scale_l c a _ i F B), (cv_scale_r c a a i F F). ring. }
  rewrite D.
  pose proof (finite_cv a a F F) as AA.
  unfold b in *. rewrite (cv_scale_r (c^2) _ (cv a a) z B AA),
    (cv_scale_l c a (cv a a) z F AA). ring.
Qed.

(* The three odd frequencies summing to 2*i+1 have lattice indices
   summing to i-1.  The convolution uses a zero extension and no wrap. *)
Theorem physical_iff m f i : nn f ->
  (self f i = - U^2 *
    cv (oddcut m (weiss f)) (cv (oddcut m (weiss f)) (oddcut m (weiss f)))
       (Z.of_nat i - 1)%Z <->
   f i = - (x i / 300) *
    cv (oddcut m (A f)) (cv (oddcut m (A f)) (oddcut m (A f)))
       (Z.of_nat i - 1)%Z).
Proof.
  intro F. rewrite (prefix_scaled m f F), U_square.
  rewrite (cube_scale (/PI) (oddcut m (A f)) _ (finite_oddcut _ _)).
  set (v := cv (oddcut m (A f)) (cv (oddcut m (A f)) (oddcut m (A f)))
               (Z.of_nat i - 1)%Z).
  pose proof (xp i) as X. pose proof PI_neq0 as P.
  replace (- (PI^4 / 300) * ((/PI)^3 * v)) with
          ((PI / x i) * (- (x i / 300) * v)) by (field; split; lra).
  unfold self. replace (PI * f i / x i) with (PI / x i * f i)
    by (unfold Rdiv; ring).
  split.
  - intros H. apply (Rmult_eq_reg_l (PI / x i)); [exact H |].
    apply Rgt_not_eq, Rdiv_lt_0_compat; [exact PI_RGT_0 |exact X].
  - intros H. rewrite H. reflexivity.
Qed.
