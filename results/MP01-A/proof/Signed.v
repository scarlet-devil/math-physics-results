(* Integer coordinates: the odd frequency 2*z+1 is reflected at -1/2.
   A convolution of two odd sequences is therefore reflected at -1. *)
Require Export Model Lattice.
Open Scope R_scope.

Lemma idx_of_nat i : idx (Z.of_nat i) = i.
Proof. rewrite idx_pos by lia. lia. Qed.

Lemma idx_outside m z :
  (z < - Z.of_nat m \/ Z.of_nat m <= z)%Z -> (m <= idx z)%nat.
Proof. unfold idx. destruct Z_lt_dec; lia. Qed.

Lemma cap_flip m u z : cap m u (-1-z)%Z = cap m u z.
Proof. unfold cap. rewrite idx_flip. reflexivity. Qed.

Lemma oddcut_flip m u z : oddcut m u (-1-z)%Z = - oddcut m u z.
Proof.
  unfold oddcut. rewrite cap_flip.
  destruct (Z_lt_dec (-1-z) 0), (Z_lt_dec z 0); try lia; ring.
Qed.

Lemma finite_cap m u : finite (cap m u).
Proof.
  exists (S m). intros z Hz. apply cap_out, idx_outside. lia.
Qed.

Lemma finite_oddcut m u : finite (oddcut m u).
Proof.
  exists (S m). intros z Hz. apply cut_out, idx_outside. lia.
Qed.

Lemma finite_chi m : finite (chi m).
Proof. unfold chi. apply finite_cap. Qed.

Lemma finite_cm m f : finite (cm m f).
Proof. unfold cm. apply finite_oddcut. Qed.

(* Pair k=i with k=-1-i.  The second operand need not be supported
   inside the same interval. *)
Lemma cv_oddcut m u v z :
  cv (oddcut m u) v z =
  sm m (fun i => u i * (v (z-Z.of_nat i)%Z - v (z+1+Z.of_nat i)%Z)).
Proof.
  unfold cv. rewrite (ts_eval _ m).
  - apply sm_ext. intros i Hi. rewrite oddcut_flip.
    rewrite cut_in by (try rewrite idx_of_nat; lia).
    rewrite idx_of_nat.
    replace (z-(-1-Z.of_nat i))%Z with (z+1+Z.of_nat i)%Z by lia.
    ring.
  - intros k Hk. rewrite cut_out by (apply idx_outside; exact Hk). ring.
Qed.

Lemma cv_cap m u v z :
  cv (cap m u) v z =
  sm m (fun i => u i * (v (z-Z.of_nat i)%Z + v (z+1+Z.of_nat i)%Z)).
Proof.
  unfold cv. rewrite (ts_eval _ m).
  - apply sm_ext. intros i Hi. rewrite cap_flip.
    rewrite cap_in by (rewrite idx_of_nat; exact Hi).
    rewrite idx_of_nat.
    replace (z-(-1-Z.of_nat i))%Z with (z+1+Z.of_nat i)%Z by lia.
    ring.
  - intros k Hk. rewrite cap_out by (apply idx_outside; exact Hk). ring.
Qed.

Lemma odd_cv_sym m u v z :
  cv (oddcut m u) (oddcut m v) (-2-z)%Z = cv (oddcut m u) (oddcut m v) z.
Proof.
  rewrite !cv_oddcut. apply sm_ext. intros i Hi.
  replace (-2-z-Z.of_nat i)%Z with (-1-(z+1+Z.of_nat i))%Z by lia.
  replace (-2-z+1+Z.of_nat i)%Z with (-1-(z-Z.of_nat i))%Z by lia.
  rewrite !oddcut_flip. ring.
Qed.

Lemma shift_corr m f l :
  cv (oddcut m (E f)) (cm m f) (Z.of_nat l-1)%Z = Corr m f l.
Proof.
  rewrite cv_oddcut. unfold Corr. apply sm_ext. intros i Hi.
  replace (Z.of_nat l-1+1+Z.of_nat i)%Z with (Z.of_nat l+Z.of_nat i)%Z by lia.
  reflexivity.
Qed.

Lemma act_cv m u v n :
  (forall z:Z, v (-2-z)%Z = v z) ->
  cv (cap m u) v (Z.of_nat n-1)%Z =
  act m u (fun l => v (Z.of_nat l-1)%Z) n.
Proof.
  intros Hsym. rewrite cv_cap. unfold act, ndist. apply sm_ext. intros i Hi.
  replace (Z.of_nat n-1+1+Z.of_nat i)%Z with (Z.of_nat (n+i+1)-1)%Z by lia.
  rewrite Z2Nat.id by lia.
  destruct (Z_lt_dec (Z.of_nat n-Z.of_nat i) 0) as [Hlt|Hge].
  - rewrite Z.abs_neq by lia.
    replace (- (Z.of_nat n-Z.of_nat i)-1)%Z
      with (-2-(Z.of_nat n-1-Z.of_nat i))%Z by lia.
    rewrite Hsym. reflexivity.
  - rewrite Z.abs_eq by lia.
    replace (Z.of_nat n-Z.of_nat i-1)%Z
      with (Z.of_nat n-1-Z.of_nat i)%Z by lia.
    reflexivity.
Qed.

(* Moving the retained interval by one lattice point changes only
   its two boundary terms.  This identity also holds for m=0. *)
Lemma chi_step m c t :
  cv (chi m) c (t-1)%Z - cv (chi m) c t =
  c (t-Z.of_nat m)%Z - c (t+Z.of_nat m)%Z.
Proof.
  unfold chi. rewrite !cv_cap.
  induction m as [|m IH].
  - replace (t-Z.of_nat O)%Z with (t+Z.of_nat O)%Z by lia.
    cbn [sm]. ring.
  - cbn [sm]. replace (t-1-Z.of_nat m)%Z with (t-Z.of_nat (S m))%Z by lia.
    replace (t-1+1+Z.of_nat m)%Z with (t+Z.of_nat m)%Z by lia.
    replace (t+1+Z.of_nat m)%Z with (t+Z.of_nat (S m))%Z by lia.
    lra.
Qed.

Lemma chi_steps m c t k :
  cv (chi m) c (t-1)%Z - cv (chi m) c (t-1+Z.of_nat k)%Z =
  sm k (fun j => c (t-Z.of_nat m+Z.of_nat j)%Z - c (t+Z.of_nat m+Z.of_nat j)%Z).
Proof.
  induction k as [|k IH].
  - replace (t-1+Z.of_nat O)%Z with (t-1)%Z by lia. cbn [sm]. ring.
  - cbn [sm]. pose proof (chi_step m c (t+Z.of_nat k)%Z) as H.
    replace (t+Z.of_nat k-1)%Z with (t-1+Z.of_nat k)%Z in H by lia.
    replace (t+Z.of_nat k-Z.of_nat m)%Z with (t-Z.of_nat m+Z.of_nat k)%Z in H by lia.
    replace (t+Z.of_nat k+Z.of_nat m)%Z with (t+Z.of_nat m+Z.of_nat k)%Z in H by lia.
    replace (t-1+Z.of_nat (S k))%Z with (t+Z.of_nat k)%Z by lia.
    lra.
Qed.

Lemma chi_window m f n i :
  cv (chi m) (cm m f) (Z.of_nat n-1-Z.of_nat i)%Z -
  cv (chi m) (cm m f) (Z.of_nat n-1+1+Z.of_nat i)%Z =
  Model.window m f n i.
Proof.
  replace (Z.of_nat n-1-Z.of_nat i)%Z with (Z.of_nat n-Z.of_nat i-1)%Z by lia.
  replace (Z.of_nat n-1+1+Z.of_nat i)%Z with
    (Z.of_nat n-Z.of_nat i-1+Z.of_nat (S (2*i)))%Z by lia.
  rewrite chi_steps. unfold Model.window. apply sm_ext. intros j Hj.
  replace (Z.of_nat n-Z.of_nat i-Z.of_nat m+Z.of_nat j)%Z with
    (Z.of_nat n-Z.of_nat m-Z.of_nat i+Z.of_nat j)%Z by lia.
  replace (Z.of_nat n-Z.of_nat i+Z.of_nat m+Z.of_nat j)%Z with
    (Z.of_nat n+Z.of_nat m-Z.of_nat i+Z.of_nat j)%Z by lia.
  reflexivity.
Qed.

Lemma zed_inner m f n :
  cv (oddcut m (E f)) (cv (chi m) (cm m f)) (Z.of_nat n-1)%Z = Zed m f n.
Proof.
  rewrite cv_oddcut. unfold Zed. apply sm_ext. intros i Hi.
  rewrite chi_window. reflexivity.
Qed.

(* Exchange the first two factors pointwise, without postulating
   an equality between functions. *)
Lemma cv_swap_pair (p q h : Z -> R) z :
  finite p -> finite q -> cv (cv p q) h z = cv (cv q p) h z.
Proof.
  intros Hp Hq. unfold cv at 1 3. apply ts_ext. intros k.
  rewrite (cv_comm p q k Hp Hq). reflexivity.
Qed.

Lemma zed_bridge m f n :
  cv (chi m) (cv (oddcut m (E f)) (cm m f)) (Z.of_nat n-1)%Z =
  Zed m f n.
Proof.
  pose proof (finite_chi m) as Hc.
  pose proof (finite_oddcut m (E f)) as He.
  pose proof (finite_cm m f) as Hm.
  rewrite <- cv_assoc by assumption.
  rewrite cv_swap_pair by assumption.
  rewrite cv_assoc by assumption. apply zed_inner.
Qed.

(* A = B-E and C = 2B-E, including the signed negative-frequency
   extension and zeros outside the retained interval. *)
Lemma oddcut_A m f z :
  oddcut m (A f) z = oddcut m B z - oddcut m (E f) z.
Proof.
  unfold oddcut, cap, A.
  destruct (lt_dec (idx z) m), (Z_lt_dec z 0); ring.
Qed.

Lemma cm_as_diff m f z :
  cm m f z = 2 * oddcut m B z - oddcut m (E f) z.
Proof.
  unfold cm, oddcut, cap, Weights.C, B, Rdiv.
  destruct (lt_dec (idx z) m), (Z_lt_dec z 0); ring.
Qed.

Lemma q_decomp m f l :
  cv (oddcut m (A f)) (oddcut m (A f)) (Z.of_nat l-1)%Z =
  cv (oddcut m B) (oddcut m B) (Z.of_nat l-1)%Z - Corr m f l.
Proof.
  rewrite <- shift_corr. set (z := (Z.of_nat l-1)%Z).
  assert (H :
    cv (oddcut m (A f)) (oddcut m (A f)) z - cv (oddcut m B) (oddcut m B) z =
    cv (oddcut m (E f)) (oddcut m B) z - cv (oddcut m B) (oddcut m (E f)) z -
    cv (oddcut m (E f)) (cm m f) z).
  { unfold cv.
    repeat rewrite <- ts_sub by
      (repeat apply finite_sub; apply finite_mul_l; apply finite_oddcut).
    apply ts_ext. intros k. rewrite !oddcut_A, cm_as_diff. ring. }
  rewrite (cv_comm (oddcut m (E f)) (oddcut m B) z) in H by apply finite_oddcut.
  lra.
Qed.

Lemma signed_x z :
  2*IZR z+1 = if Z_lt_dec z 0 then -x (idx z) else x (idx z).
Proof.
  unfold x. rewrite INR_IZR_INZ.
  destruct (Z_lt_dec z 0) as [Hlt|Hge].
  - rewrite idx_neg by lia. rewrite Z2Nat.id by lia. rewrite minus_IZR.
    change (2*IZR z+1 = -(2*(-1-IZR z)+1)). ring.
  - rewrite idx_pos by lia. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma weigh_A m f z :
  (2*IZR z+1) * oddcut m (A f) z = chi m z - cap m (F f) z.
Proof.
  rewrite signed_x. unfold oddcut, chi, cap, A, B, F.
  pose proof (xp (idx z)).
  destruct (lt_dec (idx z) m), (Z_lt_dec z 0); field; lra.
Qed.
