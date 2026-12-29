(* Real three-node Pick obstruction for the dimer, in odd-frequency units.
   The frequency order is x+2, x, x-2.  No limiting operation is used. *)
From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Module Witness3.

Definition s (X Y : R) := Y / X.
Definition d (M X Y : R) := M / (X + s X Y).
Definition g (M X Y : R) := 1 / (X + s X Y + d M X Y).

Definition entry (X Z y z : R) := (y + z) / (X + Z).

(* Real symmetric quadratic form, including both off-diagonal entries. *)
Definition pick3 (X0 X1 X2 y0 y1 y2 c0 c1 c2 : R) :=
  (c0*c0*entry X0 X0 y0 y0 + c1*c1*entry X1 X1 y1 y1
    + c2*c2*entry X2 X2 y2 y2)
  + 2 * (c0*c1*entry X0 X1 y0 y1 + c0*c2*entry X0 X2 y0 y2
    + c1*c2*entry X1 X2 y1 y2).

Definition positive3 (X0 X1 X2 y0 y1 y2 : R) :=
  forall c0 c1 c2 : R, 0 <= pick3 X0 X1 X2 y0 y1 y2 c0 c1 c2.

Definition negative3 (X0 X1 X2 y0 y1 y2 : R) :=
  exists c0 c1 c2 : R, pick3 X0 X1 X2 y0 y1 y2 c0 c1 c2 < 0.

Lemma negative_not_positive (X0 X1 X2 y0 y1 y2 : R) :
  negative3 X0 X1 X2 y0 y1 y2 -> ~positive3 X0 X1 X2 y0 y1 y2.
Proof.
  intros (c0 & c1 & c2 & H) P. specialize (P c0 c1 c2). lra.
Qed.

(* Transfer the vector (1,-2,1) through a diagonal congruence.
   Its coordinate sum vanishes, so the constant kernel drops out. *)
Lemma entry_congruence (X Z u v A b c : R) :
  0 < X -> 0 < Z -> 0 <= u -> 0 <= v ->
  ((X+u)*b) * ((Z+v)*c) * entry X Z (A/(X+u)) (A/(Z+v))
    = A * (b*c) * (1 + entry X Z u v).
Proof.
  intros. unfold entry. field. repeat split; lra.
Qed.

Lemma transfer (x u v w A : R) :
  2 < x -> 0 <= u -> 0 <= v -> 0 <= w ->
  pick3 (x+2) x (x-2) (A/(x+2+u)) (A/(x+v)) (A/(x-2+w))
    ((x+2+u)*1) ((x+v)*(-2)) ((x-2+w)*1)
  = A * pick3 (x+2) x (x-2) u v w 1 (-2) 1.
Proof.
  intros. unfold pick3. repeat rewrite entry_congruence by lra. ring.
Qed.

(* With Q_i = X_i w_i, compare the exact weighted second difference to
   Q_0 - 2 Q_1 + Q_2.  The multiplying factor on the left is positive. *)
Definition left_weight (x : R) := x*(x-1) / ((x+2)*(x+2)).
Definition right_weight (x : R) := x*(x+1) / ((x-2)*(x-2)).
Definition scale (x : R) := x*x*(x-1)*(x+1) / 2.

Lemma second_difference (x u v w : R) :
  2 < x ->
  scale x * pick3 (x+2) x (x-2) u v w 1 (-2) 1
  = left_weight x * ((x+2)*u) - 2 * (x*v) + right_weight x * ((x-2)*w).
Proof.
  intros. unfold scale, pick3, entry, left_weight, right_weight.
  field. repeat split; lra.
Qed.

Lemma quotient_le (a b c : R) : 0 < b -> a <= c*b -> a/b <= c.
Proof.
  intros Hb H. apply Rmult_le_reg_r with b; [exact Hb|].
  replace (a/b*b) with a by (field; lra). exact H.
Qed.

Lemma weights (x : R) :
  1000000000000 <= x ->
  left_weight x <= 1 /\ right_weight x <= 1 + 1/10000000000.
Proof.
  intros Hx. unfold left_weight, right_weight.
  assert (Hxx : 1000000000000 * x <= x*x) by
    (apply Rmult_le_compat_r; lra).
  split; apply quotient_le; [apply Rmult_lt_0_compat; lra | lra |
                             apply Rmult_lt_0_compat; lra | lra].
Qed.

Lemma kernel_negative (x u v w : R) :
  1000000000000 <= x -> 0 <= u -> 0 <= w ->
  (x-2)*w <= 101 ->
  (x+2)*u - 2*(x*v) + (x-2)*w <= -(1/20000000) ->
  pick3 (x+2) x (x-2) u v w 1 (-2) 1 < 0.
Proof.
  intros Hx Hu Hw Hmax Hcurv.
  apply Rmult_lt_reg_l with (scale x).
  - unfold scale. apply Rdiv_lt_0_compat; [|lra].
    repeat apply Rmult_lt_0_compat; lra.
  - rewrite second_difference by lra. rewrite Rmult_0_r.
    destruct (weights x Hx) as [Hl Hr].
    assert (Hu0 : 0 <= (x+2)*u) by (apply Rmult_le_pos; lra).
    assert (Hw0 : 0 <= (x-2)*w) by (apply Rmult_le_pos; lra).
    pose proof (Rmult_le_compat_r _ _ _ Hu0 Hl) as Hleft.
    pose proof (Rmult_le_compat_r _ _ _ Hw0 Hr) as Hright.
    lra.
Qed.

Lemma reciprocal_witness (x A u v w : R) :
  1000000000000 <= x -> 0 < A -> 0 <= u -> 0 <= v -> 0 <= w ->
  (x-2)*w <= 101 ->
  (x+2)*u - 2*(x*v) + (x-2)*w <= -(1/20000000) ->
  negative3 (x+2) x (x-2) (A/(x+2+u)) (A/(x+v)) (A/(x-2+w)).
Proof.
  intros Hx HA Hu Hv Hw Hmax Hcurv.
  exists ((x+2+u)*1), ((x+v)*(-2)), ((x-2+w)*1).
  rewrite transfer by lra.
  pose proof (kernel_negative x u v w Hx Hu Hw Hmax Hcurv) as Hneg.
  rewrite <- (Rmult_0_r A). apply Rmult_lt_compat_l; assumption.
Qed.

(* For the g samples X(s+d) differs from Y+M by M Y/(X^2+Y).
   The two endpoint errors are favourable.  Only the centre needs a
   lower bound, and the common M cancels from the second difference. *)
Lemma sample_bounds (M X Y : R) :
  1000000 <= X -> 0 < M <= 1 -> 0 <= Y <= 100 ->
  0 <= s X Y /\ X * s X Y = Y /\
  0 <= s X Y + d M X Y /\
  Y+M - 1/100000000 <= X * (s X Y + d M X Y) <= Y+M.
Proof.
  intros HX HM HY.
  assert (Hs : 0 <= s X Y).
  { unfold s, Rdiv. apply Rmult_le_pos; [lra|].
    apply Rlt_le, Rinv_0_lt_compat. lra. }
  assert (Hys : X * s X Y = Y) by (unfold s; field; lra).
  assert (Hd : 0 < d M X Y) by (unfold d; apply Rdiv_lt_0_compat; lra).
  assert (Hxx : 1000000*X <= X*X) by (apply Rmult_le_compat_r; lra).
  assert (Hcorr : X * d M X Y = M - M*Y/(X*X+Y)).
  { unfold d, s. field. repeat split; lra. }
  assert (Hlo : 0 <= M*Y/(X*X+Y)).
  { unfold Rdiv. apply Rmult_le_pos.
    - apply Rmult_le_pos; lra.
    - apply Rlt_le, Rinv_0_lt_compat. lra. }
  assert (Hhi : M*Y/(X*X+Y) <= 1/100000000).
  { apply quotient_le; [lra|].
    assert (Hmy : M*Y <= 1*Y) by (apply Rmult_le_compat_r; lra). lra. }
  rewrite Rmult_plus_distr_l, Hys, Hcorr. repeat split; lra.
Qed.

Lemma g_group (M X Y : R) :
  g M X Y = 1/(X+(s X Y + d M X Y)).
Proof.
  unfold g. replace (X + s X Y + d M X Y) with (X+(s X Y + d M X Y)) by ring.
  reflexivity.
Qed.

Theorem both_witnesses (x M Y0 Y1 Y2 : R) :
  1000000000000 <= x -> 0 < M <= 1 ->
  0 <= Y0 <= 100 -> 0 <= Y1 <= 100 -> 0 <= Y2 <= 100 ->
  Y0 - 2*Y1 + Y2 <= -(1/10000000) ->
  negative3 (x+2) x (x-2) (d M (x+2) Y0) (d M x Y1) (d M (x-2) Y2) /\
  negative3 (x+2) x (x-2) (g M (x+2) Y0) (g M x Y1) (g M (x-2) Y2).
Proof.
  intros Hx HM HY0 HY1 HY2 Hcurv.
  destruct (sample_bounds M (x+2) Y0 ltac:(lra) HM HY0)
    as (Hs0 & Hd0 & Hsd0 & Hlo0 & Hhi0).
  destruct (sample_bounds M x Y1 ltac:(lra) HM HY1)
    as (Hs1 & Hd1 & Hsd1 & Hlo1 & Hhi1).
  destruct (sample_bounds M (x-2) Y2 ltac:(lra) HM HY2)
    as (Hs2 & Hd2 & Hsd2 & Hlo2 & Hhi2).
  split.
  - unfold d. apply reciprocal_witness; lra.
  - rewrite !g_group. apply reciprocal_witness; lra.
Qed.

Theorem both_negative (x M Y0 Y1 Y2 : R) :
  1000000000000 <= x -> 0 < M <= 1 ->
  0 <= Y0 <= 100 -> 0 <= Y1 <= 100 -> 0 <= Y2 <= 100 ->
  Y0 - 2*Y1 + Y2 <= -(1/10000000) ->
  (~ positive3 (x+2) x (x-2) (d M (x+2) Y0) (d M x Y1) (d M (x-2) Y2)) /\
  (~ positive3 (x+2) x (x-2) (g M (x+2) Y0) (g M x Y1) (g M (x-2) Y2)).
Proof.
  intros Hx HM HY0 HY1 HY2 Hcurv.
  destruct (both_witnesses x M Y0 Y1 Y2 Hx HM HY0 HY1 HY2 Hcurv) as [Hd Hg].
  split; apply negative_not_positive; assumption.
Qed.

End Witness3.
