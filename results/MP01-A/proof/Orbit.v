(* Picard iteration of the normalized update, including the first
   step from nonnegative data that need not be uniformly bounded. *)
Require Export Curvature.
Open Scope R_scope.

Definition iter (m : nat) (f : nat -> R) (k : nat) : nat -> R :=
  Nat.iter k (MapY m) f.

Definition start_zero : nat -> R := fun _ => 0.
Definition start_leading (m : nat) (i : nat) :=
  if lt_dec i m then Leading m i / 100 else 0.

Lemma start_zero_nn : nn start_zero.
Proof. intro i. apply Rle_refl. Qed.

Local Lemma tail_nn m j : 0 <= tail m j.
Proof.
  unfold tail. apply sm_pos. intros k _.
  destruct (le_dec j k); [apply q0_bound; lia | apply Rle_refl].
Qed.

Lemma start_leading_nn m : nn (start_leading m).
Proof.
  intro i. unfold start_leading, Leading. destruct lt_dec; [|lra].
  pose proof (tail_nn m (m-1-i)). pose proof (tail_nn m (m+i)). lra.
Qed.

Lemma iter_zero m f : iter m f O = f.
Proof. reflexivity. Qed.

Lemma iter_step m f k : iter m f (S k) = MapY m (iter m f k).
Proof. reflexivity. Qed.

Lemma orbit_box m f : large m -> nn f -> forall k, box (iter m f (S k)).
Proof.
  intros L F k. induction k as [|k IH].
  - exact (stable m f L F).
  - exact (stable m (iter m f (S k)) L (boxnn _ IH)).
Qed.

Lemma orbit_nn m f : large m -> nn f -> forall k, nn (iter m f k).
Proof.
  intros L F [|k]; [exact F | exact (boxnn _ (orbit_box m f L F k))].
Qed.

Lemma orbit_rate m f p : large m -> fixY m p -> nn f ->
  forall k i, Rabs (iter m f (S k) i - p i) <= (1 / 2) ^ k.
Proof.
  intros L [P E] F.
  assert (B : box p) by (intro i; rewrite (E i); exact (stable m p L P i)).
  induction k as [|k IH]; intro i.
  - pose proof (orbit_box m f L F O i). specialize (B i).
    change (Rabs (iter m f (S O) i - p i) <= 1). apply Rabs_le. lra.
  - rewrite iter_step, (E i).
    pose proof (map_lip m (iter m f (S k)) p ((1 / 2)^k)
      (orbit_box m f L F k) B (pow_le (1 / 2) k ltac:(lra)) IH i) as H.
    change (Rabs (MapY m (iter m f (S k)) i - MapY m p i)
            <= (1 / 2) * (1 / 2) ^ k). lra.
Qed.

(* The index N is independent of the lattice coordinate. *)
Theorem orbit_uniform m f p : large m -> fixY m p -> nn f ->
  forall eps : R, 0 < eps -> exists N : nat, forall k : nat, (N <= k)%nat ->
    forall i, Rabs (iter m f k i - p i) < eps.
Proof.
  intros L P F eps H.
  assert (K : Rabs (1 / 2) < 1) by (apply Rabs_def1; lra).
  destruct (pow_lt_1_zero (1 / 2) K eps H) as [n A].
  exists (S n). intros [|k] Hk i; [lia|].
  eapply Rle_lt_trans; [apply (orbit_rate m f p L P F k i) |].
  eapply Rle_lt_trans; [apply Rle_abs | apply A; lia].
Qed.

Corollary common_limit m : large m ->
  exists p, fixY m p /\
    (forall q, fixY m q -> forall i, p i = q i) /\
    (forall f, nn f -> forall eps : R, 0 < eps ->
      exists N : nat, forall k : nat, (N <= k)%nat ->
        forall i, Rabs (iter m f k i - p i) < eps).
Proof.
  intro L. destruct (existence m L) as [p P]. exists p.
  split; [exact P|]. split.
  - intros q Q. exact (uniqueness m p q L P Q).
  - intros f F. exact (orbit_uniform m f p L P F).
Qed.
