(* Finite sums and convolution on the integer lattice. *)
Require Export Base.
From Coq Require Import FunctionalExtensionality.
Open Scope R_scope.

Definition finite (f : Z -> R) :=
  exists n : nat, forall z, (Z.of_nat n <= Z.abs z)%Z -> f z = 0.

Definition ts_window (f : Z -> R) (n : nat) :=
  forall z, (z < - Z.of_nat n \/ Z.of_nat n <= z)%Z -> f z = 0.

Definition paired (f : Z -> R) (n : nat) :=
  sm n (fun i => f (Z.of_nat i) + f (-1 - Z.of_nat i)%Z).

(* Use just the two decision principles already used by Coq's standard
   classical reals.  The default radius on unbounded supports has no
   mathematical meaning.  Every reindexing rule below requires support. *)
Local Definition window_test f :=
  ClassicalDedekindReals.sig_forall_dec (fun n => ~ ts_window f n)
    (fun n => match ClassicalDedekindReals.sig_not_dec (ts_window f n) with
              | left H => right H | right H => left H end).

Definition ts (f : Z -> R) : R :=
  match window_test f with
  | inleft s => paired f (proj1_sig s)
  | inright _ => 0
  end.

Definition cv (f g : Z -> R) (z : Z) :=
  ts (fun k : Z => f k * g (z - k)%Z).

Local Lemma paired_more f n m :
  ts_window f n -> (n <= m)%nat -> paired f m = paired f n.
Proof.
  intros H le. induction le as [|m le IH]; [reflexivity|].
  change (paired f m + (f (Z.of_nat m) + f (-1 - Z.of_nat m)%Z) = paired f n).
  rewrite IH, (H (Z.of_nat m)), (H (-1 - Z.of_nat m)%Z) by lia. ring.
Qed.

Lemma ts_eval f n :
  (forall z, (z < - Z.of_nat n \/ Z.of_nat n <= z)%Z -> f z = 0) ->
  ts f = sm n (fun i => f (Z.of_nat i) + f (-1 - Z.of_nat i)%Z).
Proof.
  intro H. unfold ts. destruct (window_test f) as [[m E]|N].
  - change (paired f m = paired f n).
    destruct (Req_dec (paired f m) (paired f n)) as [A|B]; [exact A|].
    exfalso. apply E. intro M. apply B.
    rewrite <- (paired_more f m (m+n) M) by lia.
    apply paired_more; [exact H|lia].
  - exfalso. exact (N n H).
Qed.

Lemma ts_ext (f g : Z -> R) : (forall i, f i = g i) -> ts f = ts g.
Proof. intro H. rewrite (functional_extensionality _ _ H). reflexivity. Qed.

Lemma ts_zero : ts (fun _ => 0) = 0.
Proof. apply (ts_eval _ 0%nat). reflexivity. Qed.

Lemma finite_ext (f g : Z -> R) : finite f -> (forall z, f z = g z) -> finite g.
Proof.
  intros [n H] E. exists n. intros z A. rewrite <- E. exact (H z A).
Qed.

Lemma finite_zero : finite (fun _ => 0).
Proof. exists 0%nat. reflexivity. Qed.

Lemma finite_add f g : finite f -> finite g -> finite (fun z => f z + g z).
Proof.
  intros [n F] [m G]. exists (n + m)%nat. intros z H.
  rewrite F, G by lia. ring.
Qed.

Lemma finite_sub f g : finite f -> finite g -> finite (fun z => f z - g z).
Proof.
  intros [n F] [m G]. exists (n + m)%nat. intros z H.
  rewrite F, G by lia. ring.
Qed.

Lemma finite_mul_l f (g : Z -> R) : finite f -> finite (fun z => f z * g z).
Proof. intros [n F]. exists n. intros z H. rewrite F by lia. ring. Qed.

Lemma finite_mul_r (f : Z -> R) g : finite g -> finite (fun z => f z * g z).
Proof. intros [n G]. exists n. intros z H. rewrite G by lia. ring. Qed.

Lemma finite_scale c f : finite f -> finite (fun z => c * f z).
Proof. exact (finite_mul_r (fun _ => c) f). Qed.

Lemma finite_shift f a : finite f -> finite (fun z => f (z + a)%Z).
Proof.
  intros [n F]. exists (n + Z.to_nat (Z.abs a))%nat.
  intros z H. apply F. lia.
Qed.

Lemma finite_reflect f : finite f -> finite (fun z => f (-z)%Z).
Proof. intros [n F]. exists n. intros z H. apply F. lia. Qed.

Lemma finite_flip f a : finite f -> finite (fun z => f (a - z)%Z).
Proof.
  intros [n F]. exists (n + Z.to_nat (Z.abs a))%nat.
  intros z H. apply F. lia.
Qed.

Lemma ts_add f g : finite f -> finite g ->
  ts (fun z => f z + g z) = ts f + ts g.
Proof.
  intros [n F] [m G]. set (k := (n + m)%nat).
  rewrite (ts_eval f k) by (intros; apply F; unfold k in *; lia).
  rewrite (ts_eval g k) by (intros; apply G; unfold k in *; lia).
  rewrite (ts_eval _ k) by (intros; rewrite F, G by (unfold k in *; lia); ring).
  rewrite <- sm_add. apply sm_ext. intros. ring.
Qed.

Lemma ts_sub f g : finite f -> finite g ->
  ts (fun z => f z - g z) = ts f - ts g.
Proof.
  intros [n F] [m G]. set (k := (n + m)%nat).
  rewrite (ts_eval f k) by (intros; apply F; unfold k in *; lia).
  rewrite (ts_eval g k) by (intros; apply G; unfold k in *; lia).
  rewrite (ts_eval _ k) by (intros; rewrite F, G by (unfold k in *; lia); ring).
  rewrite <- sm_sub. apply sm_ext. intros. ring.
Qed.

Lemma ts_scale c f : finite f -> ts (fun z => c * f z) = c * ts f.
Proof.
  intros [n F].
  rewrite (ts_eval f n) by (intros; apply F; lia).
  rewrite (ts_eval _ n) by (intros; rewrite F by lia; ring).
  rewrite <- sm_mul. apply sm_ext. intros. ring.
Qed.

Lemma ts_scale_r c f : finite f -> ts (fun z => f z * c) = ts f * c.
Proof.
  intro F. rewrite (Rmult_comm (ts f) c), <- ts_scale by assumption.
  apply ts_ext. intros. ring.
Qed.

(* One step of translation leaves just the two boundary values. *)
Local Lemma paired_step (f : Z -> R) n :
  paired (fun z => f (z + 1)%Z) n - paired f n =
  f (Z.of_nat n) - f (-Z.of_nat n)%Z.
Proof.
  induction n as [|n IH].
  - change (0 - 0 = f 0%Z - f 0%Z). ring.
  - change (paired (fun z => f (z + 1)%Z) n +
           (f (Z.of_nat n + 1)%Z + f (-1 - Z.of_nat n + 1)%Z) -
           (paired f n + (f (Z.of_nat n) + f (-1 - Z.of_nat n)%Z)) =
           f (Z.of_nat (S n)) - f (-Z.of_nat (S n))%Z).
    replace (-1 - Z.of_nat n + 1)%Z with (-Z.of_nat n)%Z by lia.
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
    replace (-(Z.of_nat n + 1))%Z with (-1 - Z.of_nat n)%Z by lia. lra.
Qed.

Local Lemma ts_step f : finite f -> ts (fun z => f (z + 1)%Z) = ts f.
Proof.
  intros [n F].
  rewrite (ts_eval f n) by (intros; apply F; lia).
  rewrite (ts_eval _ n) by (intros; apply F; lia).
  change (paired (fun z => f (z + 1)%Z) n = paired f n).
  pose proof (paired_step f n) as H.
  rewrite (F (Z.of_nat n)), (F (-Z.of_nat n)%Z) in H by lia. lra.
Qed.

Lemma ts_shift f a : finite f -> ts (fun z => f (z + a)%Z) = ts f.
Proof.
  intro F. induction a as [|a IH|a IH] using Z.peano_ind.
  - apply ts_ext. intro z. f_equal. lia.
  - rewrite <- IH.
    rewrite <- (ts_step _ (finite_shift f a F)).
    apply ts_ext. intro z. f_equal. lia.
  - rewrite <- IH.
    rewrite <- (ts_step _ (finite_shift f (Z.pred a) F)).
    apply ts_ext. intro z. f_equal. lia.
Qed.

Lemma ts_reflect f : finite f -> ts (fun z => f (-z)%Z) = ts f.
Proof.
  intro F. rewrite <- (ts_shift _ 1%Z (finite_reflect f F)).
  destruct F as [n F].
  rewrite (ts_eval f n) by (intros; apply F; lia).
  rewrite (ts_eval _ n) by (intros; apply F; lia).
  apply sm_ext. intros i _.
  replace (-(Z.of_nat i + 1))%Z with (-1 - Z.of_nat i)%Z by lia.
  replace (-(-1 - Z.of_nat i + 1))%Z with (Z.of_nat i) by lia. ring.
Qed.

Lemma ts_flip f a : finite f -> ts (fun z => f (a - z)%Z) = ts f.
Proof.
  intro F. rewrite <- (ts_shift f a F).
  rewrite <- (ts_reflect _ (finite_shift f a F)).
  apply ts_ext. intro z. f_equal. lia.
Qed.

Lemma finite_cv f g : finite f -> finite g -> finite (cv f g).
Proof.
  intros [n F] [m G]. exists (n + m)%nat. intros z H. unfold cv.
  rewrite <- ts_zero. apply ts_ext. intro k.
  destruct (Z_le_gt_dec (Z.of_nat n) (Z.abs k)).
  - rewrite F by lia. ring.
  - rewrite G by lia. ring.
Qed.

Lemma cv_comm f g z : finite f -> finite g -> cv f g z = cv g f z.
Proof.
  intros F G. unfold cv.
  rewrite <- (ts_flip _ z (finite_mul_l f (fun i => g (z-i)%Z) F)).
  apply ts_ext. intro k. replace (z - (z - k))%Z with k by lia. ring.
Qed.

Lemma cv_ext (f f' g g' : Z -> R) z :
  (forall i, f i = f' i) -> (forall i, g i = g' i) ->
  cv f g z = cv f' g' z.
Proof.
  intros F G. unfold cv. apply ts_ext. intro k. rewrite F, G. reflexivity.
Qed.

Lemma cv_add_l f g h z : finite f -> finite g -> finite h ->
  cv (fun i => f i + g i) h z = cv f h z + cv g h z.
Proof.
  intros F G H. unfold cv.
  rewrite <- ts_add by (apply finite_mul_l; assumption).
  apply ts_ext. intro i. ring.
Qed.

Lemma cv_sub_l f g h z : finite f -> finite g -> finite h ->
  cv (fun i => f i - g i) h z = cv f h z - cv g h z.
Proof.
  intros F G H. unfold cv.
  rewrite <- ts_sub by (apply finite_mul_l; assumption).
  apply ts_ext. intro i. ring.
Qed.

Lemma cv_add_r f g h z : finite f -> finite g -> finite h ->
  cv f (fun i => g i + h i) z = cv f g z + cv f h z.
Proof.
  intros F G H. unfold cv.
  rewrite <- ts_add by (apply finite_mul_l; assumption).
  apply ts_ext. intro i. ring.
Qed.

Lemma cv_sub_r f g h z : finite f -> finite g -> finite h ->
  cv f (fun i => g i - h i) z = cv f g z - cv f h z.
Proof.
  intros F G H. unfold cv.
  rewrite <- ts_sub by (apply finite_mul_l; assumption).
  apply ts_ext. intro i. ring.
Qed.

Lemma cv_scale_l c f g z : finite f -> finite g ->
  cv (fun i => c * f i) g z = c * cv f g z.
Proof.
  intros F G. unfold cv.
  rewrite <- ts_scale by (apply finite_mul_l; assumption).
  apply ts_ext. intro i. ring.
Qed.

Lemma cv_scale_r c f g z : finite f -> finite g ->
  cv f (fun i => c * g i) z = c * cv f g z.
Proof.
  intros F G. unfold cv.
  rewrite <- ts_scale by (apply finite_mul_l; assumption).
  apply ts_ext. intro i. ring.
Qed.

Lemma cv_deriv f g z : finite f -> finite g ->
  IZR z * cv f g z =
    cv (fun i => IZR i * f i) g z + cv f (fun i => IZR i * g i) z.
Proof.
  intros F G. unfold cv.
  rewrite <- ts_scale by (apply finite_mul_l; assumption).
  rewrite <- ts_add.
  - apply ts_ext. intro i. rewrite minus_IZR. ring.
  - apply finite_mul_l, finite_mul_r, F.
  - apply finite_mul_l, F.
Qed.

(* Expand a sum supported in a fixed rectangle, retaining both signs
   in each coordinate.  The rectangle is independent of the outer index. *)
Local Lemma ts_rect (A : Z -> Z -> R) (m n : nat) :
  (forall i j, (Z.of_nat m <= Z.abs i \/ Z.of_nat n <= Z.abs j)%Z ->
               A i j = 0) ->
  ts (fun i => ts (fun j => A i j)) =
    sm m (fun k => sm n (fun l =>
        (A (Z.of_nat k) (Z.of_nat l) + A (Z.of_nat k) (-1 - Z.of_nat l)%Z)
      + (A (-1 - Z.of_nat k)%Z (Z.of_nat l)
       + A (-1 - Z.of_nat k)%Z (-1 - Z.of_nat l)%Z))).
Proof.
  intro H. rewrite (ts_eval _ m).
  - apply sm_ext. intros k _. rewrite sm_add.
    rewrite (ts_eval (fun j => A (Z.of_nat k) j) n) by (intros; apply H; lia).
    rewrite (ts_eval (fun j => A (-1-Z.of_nat k)%Z j) n)
      by (intros; apply H; lia). reflexivity.
  - intros i E. rewrite <- ts_zero. apply ts_ext. intro j. apply H. lia.
Qed.

Lemma ts_swap (A : Z -> Z -> R) (m n : nat) :
  (forall i j, (Z.of_nat m <= Z.abs i \/ Z.of_nat n <= Z.abs j)%Z ->
               A i j = 0) ->
  ts (fun i => ts (fun j => A i j)) = ts (fun j => ts (fun i => A i j)).
Proof.
  intro H. rewrite (ts_rect A m n H).
  rewrite (ts_rect (fun j i => A i j) n m) by (intros; apply H; tauto).
  rewrite sm_swap. apply sm_ext. intros k _. apply sm_ext. intros l _. ring.
Qed.

Lemma cv_assoc f g h z : finite f -> finite g -> finite h ->
  cv (cv f g) h z = cv f (cv g h) z.
Proof.
  intros F G H.
  (* The intermediate lattice index i lies in the support of h(z-i);
     k lies in the support of f. *)
  set (A := fun i k : Z => f k * g (i-k)%Z * h (z-i)%Z).
  transitivity (ts (fun i => ts (fun k => A i k))).
  - unfold cv. apply ts_ext. intro i. unfold A.
    symmetry. apply ts_scale_r. apply finite_mul_l. exact F.
  - destruct (finite_flip h z H) as [m M].
    destruct F as [n N].
    rewrite (ts_swap A m n).
    + unfold cv. apply ts_ext. intro k.
      rewrite <- (ts_shift (fun i => A i k) k).
      * rewrite <- ts_scale by (apply finite_mul_l; exact G).
        apply ts_ext. intro j. unfold A.
        replace (j + k - k)%Z with j by lia.
        replace (z - (j + k))%Z with (z - k - j)%Z by lia. ring.
      * unfold A. apply finite_mul_r, finite_flip, H.
    + intros i k [E|E]; unfold A.
      * rewrite M by assumption. ring.
      * rewrite N by assumption. ring.
Qed.

(* The three contributions of the signed odd index are identical
   under permutation of the convolution factors. *)
Lemma cube_rule a z : finite a ->
  (2 * IZR z + 3) * cv a (cv a a) z =
  3 * cv (fun i => (2 * IZR i + 1) * a i) (cv a a) z.
Proof.
  intro F.
  set (b := fun i => IZR i * a i).
  assert (B : finite b) by (unfold b; apply finite_mul_r, F).
  pose proof (finite_cv a a F F) as AA.
  pose proof (finite_cv b a B F) as BA.
  assert (pair : (fun i => IZR i * cv a a i) = (fun i => 2 * cv b a i)).
  { apply functional_extensionality. intro i.
    rewrite (cv_deriv a a i F F). fold b.
    rewrite (cv_comm a b i F B). ring. }
  pose proof (cv_deriv a (cv a a) z F AA) as H.
  rewrite pair, (cv_scale_r 2 a (cv b a) z F BA),
    (cv_comm a (cv b a) z F BA), (cv_assoc b a a z B F F) in H.
  assert (odd : (fun i => (2 * IZR i + 1) * a i) = (fun i => 2 * b i + a i)).
  { apply functional_extensionality. intro i. unfold b. ring. }
  rewrite odd, (cv_add_l _ _ _ _ (finite_scale 2 b B) F AA),
    (cv_scale_l 2 b (cv a a) z B AA).
  fold b in H. lra.
Qed.
