(* A uniform contraction on the countable unit cube.  All equalities
   between sequences in the statements are expressed coordinatewise. *)
From Coq Require Import Reals Lra Psatz Lia.
Open Scope R_scope.

Definition box (f : nat -> R) := forall i : nat, 0 <= f i <= 1.

Local Lemma box_diameter (f g : nat -> R) :
  box f -> box g -> forall i, Rabs (f i - g i) <= 1.
Proof.
  intros F G i. specialize (F i). specialize (G i). apply Rabs_le. lra.
Qed.

Local Lemma geometric_small (eps : R) :
  0 < eps -> exists n : nat, (1 / 2) ^ n < eps.
Proof.
  intros H.
  assert (K : Rabs (1 / 2) < 1) by (apply Rabs_def1; lra).
  destruct (pow_lt_1_zero (1 / 2) K eps H) as [n B].
  exists n. eapply Rle_lt_trans; [apply Rle_abs | apply B; lia].
Qed.

Local Lemma geometric_eq (x y : R) :
  (forall n : nat, Rdist x y <= (1 / 2) ^ n) -> x = y.
Proof.
  intros B. destruct (Req_dec x y) as [H|H]; [assumption |].
  assert (D : 0 < Rdist x y) by (apply Rabs_pos_lt; lra).
  destruct (geometric_small _ D) as [n Hn].
  specialize (B n). lra.
Qed.

Local Lemma constant_cv (a : R) : Un_cv (fun _ => a) a.
Proof.
  intros eps H. exists 0%nat. intros n _. rewrite Rdist_eq. exact H.
Qed.

Theorem box_fix (T : (nat -> R) -> (nat -> R))
  (stable : forall f, box f -> box (T f))
  (lip : forall f g D, box f -> box g -> 0 <= D ->
         (forall i, Rabs (f i - g i) <= D) ->
         forall i, Rabs (T f i - T g i) <= D / 2) :
  exists f, box f /\ forall i, f i = T f i.
Proof.
  set (u := fun n : nat => Nat.iter n T (fun _ : nat => 0)).
  assert (inside : forall n, box (u n)).
  { induction n as [|n IH].
    - unfold box, u. cbn. intros i. lra.
    - exact (stable (u n) IH). }

  (* Any two iterates in the tail share the first k applications of T
     to two elements of a set of diameter at most one. *)
  assert (tail : forall k n m : nat, (k <= n)%nat -> (k <= m)%nat ->
                 forall i, Rdist (u n i) (u m i) <= (1 / 2) ^ k).
  { induction k as [|k IH].
    - intros n m _ _. exact (box_diameter _ _ (inside n) (inside m)).
    - intros [|n] [|m] Hn Hm i; try lia.
      change (Rabs (T (u n) i - T (u m) i) <= (1 / 2) * (1 / 2) ^ k).
      replace ((1 / 2) * (1 / 2) ^ k) with ((1 / 2) ^ k / 2) by lra.
      apply lip; [apply inside | apply inside | apply pow_le; lra |].
      apply IH; lia. }

  assert (cauchy : forall i, Cauchy_crit (fun n => u n i)).
  { intros i eps H. destruct (geometric_small eps H) as [k B].
    exists k. intros n m Hn Hm.
    exact (Rle_lt_trans _ _ _ (tail k n m Hn Hm i) B). }
  pose (limit := fun i => R_complete (fun n => u n i) (cauchy i)).
  pose (f := fun i => proj1_sig (limit i)).
  assert (cv : forall i, Un_cv (fun n => u n i) (f i)).
  { intro i. exact (proj2_sig (limit i)). }
  assert (F : box f).
  { intro i. split.
    - refine (Rle_cv_lim _ (constant_cv 0) (cv i)).
      intro n. exact (proj1 (inside n i)).
    - refine (Rle_cv_lim _ (cv i) (constant_cv 1)).
      intro n. exact (proj2 (inside n i)). }

  (* Pass the tail estimate to the coordinatewise limit.  Its rate
     is independent of the coordinate, as required to apply lip. *)
  assert (rate : forall n i, Rdist (u n i) (f i) <= (1 / 2) ^ n).
  { intros n i.
    pose proof (CV_shift' _ n _ (cv i)) as shift.
    pose proof (cv_cvabs _ _ (CV_minus _ _ _ _ (constant_cv (u n i)) shift)) as C.
    refine (Rle_cv_lim _ C (constant_cv ((1 / 2) ^ n))).
    intro m. apply tail; lia. }
  exists f. split; [exact F | intro i].
  apply geometric_eq. intro n.
  eapply Rle_trans; [apply (Rdist_tri _ _ (u (S n) i)) |].
  rewrite (Rdist_sym (f i) _).
  pose proof (rate (S n) i) as A.
  change (Rdist (u (S n) i) (f i) <= (1 / 2) * (1 / 2) ^ n) in A.
  assert (B : Rdist (u (S n) i) (T f i) <= (1 / 2) ^ n / 2).
  { exact (lip (u n) f _ (inside n) F (pow_le (1 / 2) n ltac:(lra)) (rate n) i). }
  lra.
Qed.

Theorem box_unique (T : (nat -> R) -> (nat -> R))
  (lip : forall f g D, box f -> box g -> 0 <= D ->
         (forall i, Rabs (f i - g i) <= D) ->
         forall i, Rabs (T f i - T g i) <= D / 2)
  (f g : nat -> R) :
  box f -> box g -> (forall i, f i = T f i) ->
  (forall i, g i = T g i) -> forall i, f i = g i.
Proof.
  intros F G Ef Eg.
  assert (bound : forall n : nat, forall i, Rdist (f i) (g i) <= (1 / 2) ^ n).
  { induction n as [|n IH].
    - exact (box_diameter f g F G).
    - intro i. rewrite (Ef i), (Eg i).
      change (Rabs (T f i - T g i) <= (1 / 2) * (1 / 2) ^ n).
      replace ((1 / 2) * (1 / 2) ^ n) with ((1 / 2) ^ n / 2) by lra.
      apply lip; [exact F | exact G | apply pow_le; lra | exact IH]. }
  intro i. apply geometric_eq. intro n. exact (bound n i).
Qed.
