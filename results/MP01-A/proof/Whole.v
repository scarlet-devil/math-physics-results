(* The usual real quadratic-form test on the whole m by m matrix is
   equivalent to testing all finite lists of indices.  The proof permits
   repeated indices, zero coefficients and the empty list. *)
Require Export Base Cayley.
Open Scope R_scope.

Definition wholePSD (m : nat) (h : R) (y : nat -> R) :=
  forall c : nat -> R,
    0 <= sm m (fun i => sm m (fun j => c i * c j *
      disk_entry h (x i) (x j) (y i) (y j))).

(* Combine the coefficients of all occurrences of i into one coefficient. *)
Local Definition pushvec (r : nat) (ids : nat -> nat) (c : nat -> R) (i : nat) :=
  sm r (fun p => if Nat.eq_dec (ids p) i then c p else 0).

Local Lemma sumvanish m f :
  (forall i, (i < m)%nat -> f i = 0) -> sm m f = 0.
Proof. intro H. rewrite (sm_ext m f _ H), sm_const. ring. Qed.

Local Lemma isolate m n a (f : nat -> R) : (n < m)%nat ->
  sm m (fun i => (if Nat.eq_dec n i then a else 0) * f i) = a * f n.
Proof.
  intro H. replace m with (n + S (m - S n))%nat by lia.
  rewrite sm_split, sm_head, Nat.add_0_r.
  destruct (Nat.eq_dec n n); [|lia].
  rewrite sumvanish, sumvanish.
  - ring.
  - intros. destruct Nat.eq_dec; [lia|ring].
  - intros. destruct Nat.eq_dec; [lia|ring].
Qed.

Local Lemma sum_push m r ids c (f : nat -> R) :
  (forall p, (p < r)%nat -> (ids p < m)%nat) ->
  sm m (fun i => pushvec r ids c i * f i) = sm r (fun p => c p * f (ids p)).
Proof.
  intro H. transitivity (sm m (fun i => sm r (fun p =>
    (if Nat.eq_dec (ids p) i then c p else 0) * f i))).
  - apply sm_ext. intros i _. unfold pushvec. rewrite Rmult_comm, <- sm_mul.
    apply sm_ext. intros. ring.
  - rewrite sm_swap. apply sm_ext. intros. apply isolate. auto.
Qed.

Local Lemma push_quad m r ids c (K : nat -> nat -> R) :
  (forall p, (p < r)%nat -> (ids p < m)%nat) ->
  sm m (fun i => sm m (fun j => pushvec r ids c i * pushvec r ids c j * K i j)) =
  sm r (fun p => sm r (fun q => c p * c q * K (ids p) (ids q))).
Proof.
  intro H. transitivity (sm m (fun i => pushvec r ids c i *
    sm m (fun j => pushvec r ids c j * K i j))).
  - apply sm_ext. intros. rewrite <- sm_mul. apply sm_ext. intros. ring.
  - rewrite sum_push by exact H. apply sm_ext. intros. rewrite sum_push by exact H.
    rewrite <- sm_mul. apply sm_ext. intros. ring.
Qed.

Theorem same_PSD m h y : wholePSD m h y <-> DiskPSD m h y.
Proof.
  split.
  - intros G r ids c HI.
    rewrite <- (push_quad m r ids c (fun i j =>
      disk_entry h (x i) (x j) (y i) (y j)) HI).
    apply G.
  - intros G c. exact (G m (fun p => p) c (fun p H => H)).
Qed.
