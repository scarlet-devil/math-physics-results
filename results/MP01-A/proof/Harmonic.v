Require Import Free Signed.
Open Scope R_scope.

(* The factor 2*z+1 cancels the odd harmonic denominator, on both
   halves of the same finite frequency window. *)
Local Lemma hc_weight m z :
 IZR (2*z+1) * oddcut m B z = chi m z.
Proof.
 unfold chi. destruct (lt_dec (idx z) m) as [H|H].
 - rewrite cap_in by lia. destruct (Z_lt_dec z 0) as [Hz|Hz].
   + rewrite cut_minus by lia. rewrite idx_neg by lia. unfold B,x.
     rewrite INR_IZR_INZ, Z2Nat.id by lia.
     rewrite !plus_IZR, !mult_IZR, !minus_IZR. pose proof (IZR_le z (-1) ltac:(lia)). field; lra.
   + rewrite cut_in by lia. rewrite idx_pos by lia. unfold B,x.
     rewrite INR_IZR_INZ, Z2Nat.id by lia.
     rewrite plus_IZR, mult_IZR. pose proof (IZR_le 0 z ltac:(lia)). field; lra.
 - rewrite cut_out, cap_out by lia. ring.
Qed.

Local Lemma hc_part m l :
 cv (oddcut m B) (chi m) (Z.of_nat l-1)%Z = fpart m l.
Proof.
 rewrite cv_oddcut. unfold fpart. apply sm_ext. intros i Hi.
 unfold chi, cap, fg, B.
 destruct (lt_dec (idx (Z.of_nat l-1-Z.of_nat i)) m),
          (lt_dec (idx (Z.of_nat l-1+1+Z.of_nat i)) m),
          (le_dec m (l+i));
   try destruct (le_dec l (m+i));
   first [ring|unfold idx in *; repeat destruct Z_lt_dec; lia].
Qed.

Local Lemma hc_zero m :
 cv (oddcut m B) (oddcut m B) (Z.of_nat O-1)%Z = q0 m O.
Proof.
 rewrite cv_oddcut. unfold q0. rewrite <- sm_mul.
 apply sm_ext. intros i Hi. replace (Z.of_nat O-1)%Z with (-1)%Z by lia.
 replace (-1+1+Z.of_nat i)%Z with (Z.of_nat i) by lia.
 rewrite oddcut_flip, cut_in by (try rewrite idx_of_nat; lia).
 rewrite idx_of_nat. unfold B. pose proof (x_ge i). field; lra.
Qed.

Local Lemma hc_flux m l :
 2 * INR l * cv (oddcut m B) (oddcut m B) (Z.of_nat l-1)%Z =
  cv (chi m) (oddcut m B) (Z.of_nat l-1)%Z +
  cv (oddcut m B) (chi m) (Z.of_nat l-1)%Z.
Proof.
 unfold cv. rewrite <- ts_scale by (apply finite_mul_l, finite_oddcut).
 rewrite <- ts_add by (apply finite_mul_l; first [apply finite_chi|apply finite_oddcut]).
 apply ts_ext. intro k. rewrite <- !hc_weight.
 rewrite INR_IZR_INZ, !plus_IZR, !mult_IZR, !minus_IZR. ring.
Qed.

Lemma q0_cv m (l:nat) :
 cv (oddcut m B) (oddcut m B) (Z.of_nat l-1)%Z = q0 m l.
Proof.
 destruct l as [|k]; [apply hc_zero|].
 pose proof (hc_flux m (S k)) as H.
 rewrite (cv_comm (chi m) (oddcut m B)) in H by
   (first [apply finite_chi|apply finite_oddcut]).
 rewrite !hc_part in H. unfold q0.
 assert (Hp : 0 < INR (S k)) by (apply lt_0_INR;lia).
 apply Rmult_eq_reg_l with (2 * INR (S k)); [|lra].
 rewrite H. field; lra.
Qed.
