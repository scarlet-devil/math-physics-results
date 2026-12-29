Require Import Base Witness.
Open Scope R_scope.

(* W(i*t) = (t-1)/(t+1). At i*h*X the physical sample is -i*h*y.
   The upper-half-plane Pick test uses its negative, i*h*y. Both
   Cayley images are real, so the conjugates in the disk kernel drop out. *)
Definition diskW (t:R) := (t-1)/(t+1).
Definition disk_entry (h X Z y z:R) :=
  (1 - diskW (h*y) * diskW (h*z)) /
  (1 - diskW (h*X) * diskW (h*Z)).

(* The list has length r and its p-th index is ids p for 0 <= p < r.
   All real coefficients and all lists, including repetitions, are tested. *)
Definition DiskPSD (m:nat) (h:R) (y:nat->R) :=
  forall (r:nat) (ids:nat->nat) (c:nat->R),
    (forall p, (p<r)%nat -> (ids p<m)%nat) ->
    0 <= sm r (fun p => sm r (fun q => c p * c q *
           disk_entry h (x (ids p)) (x (ids q)) (y (ids p)) (y (ids q)))).

Lemma disk_factor (a b:R) : 0<a -> 0<b ->
  1 - diskW a * diskW b = (2*(a+b))/((a+1)*(b+1)).
Proof. intros. unfold diskW. field. repeat split; lra. Qed.

Lemma disk_denominator (a b:R) : 0<a -> 0<b ->
  0 < 1 - diskW a * diskW b.
Proof.
  intros Ha Hb. rewrite disk_factor by assumption.
  apply Rdiv_lt_0_compat; [lra|apply Rmult_lt_0_compat; lra].
Qed.

(* Multiply each coefficient by the inverse diagonal factor
   (1+h*y)/(1+h*X), recovering the half-plane Gram form exactly. *)
Definition disk_coef (h X y c:R) := c * ((h*y+1)/(h*X+1)).
Lemma disk_congruence (h X Z y z c d:R) :
  0<h -> 0<X -> 0<Z -> 0<y -> 0<z ->
  disk_coef h X y c * disk_coef h Z z d * disk_entry h X Z y z =
  c*d*Witness3.entry X Z y z.
Proof.
  intros Hh HX HZ Hy Hz.
  assert (0<h*X) by (apply Rmult_lt_0_compat; assumption).
  assert (0<h*Z) by (apply Rmult_lt_0_compat; assumption).
  assert (0<h*y) by (apply Rmult_lt_0_compat; assumption).
  assert (0<h*z) by (apply Rmult_lt_0_compat; assumption).
  unfold disk_coef, disk_entry, Witness3.entry.
  rewrite !disk_factor by assumption. field. repeat split; lra.
Qed.

Lemma disk_sublist m h y :
  0<h -> (forall n,(n<m)%nat -> 0<y n) -> DiskPSD m h y ->
  forall (r:nat) (ids:nat->nat) (c:nat->R),
    (forall p, (p<r)%nat -> (ids p<m)%nat) ->
    0 <= sm r (fun p => sm r (fun q => c p * c q *
       Witness3.entry (x (ids p)) (x (ids q)) (y (ids p)) (y (ids q)))).
Proof.
  intros Hh Hy H r ids c HI.
  specialize (H r ids (fun p => disk_coef h (x (ids p)) (y (ids p)) (c p)) HI).
  eapply Rle_trans; [exact H|]. apply Req_le.
  apply sm_ext. intros p Hp. apply sm_ext. intros q Hq.
  apply disk_congruence; [assumption| | |apply Hy, HI, Hp|apply Hy, HI, Hq];
    (apply Rlt_le_trans with 1; [lra|apply x_ge]).
Qed.

Local Definition disk_sel {A:Type} (a b c:A) (p:nat) : A :=
  match p with O=>a | S O=>b | _=>c end.
Local Lemma disk_symm X Z y z :
  Witness3.entry X Z y z = Witness3.entry Z X z y.
Proof.
  unfold Witness3.entry. rewrite (Rplus_comm y z), (Rplus_comm X Z). reflexivity.
Qed.

Lemma disk_triple m h y i j k :
  0<h -> (forall n,(n<m)%nat -> 0<y n) -> DiskPSD m h y ->
  (i<m)%nat -> (j<m)%nat -> (k<m)%nat ->
  Witness3.positive3 (x i) (x j) (x k) (y i) (y j) (y k).
Proof.
  intros Hh Hy HD Hi Hj Hk c0 c1 c2.
  assert (HL : forall p, (p<3)%nat -> (disk_sel i j k p < m)%nat).
  { intros [|[|p]] Hp; cbn [disk_sel]; assumption. }
  pose proof (disk_sublist m h y Hh Hy HD 3 (disk_sel i j k)
             (disk_sel c0 c1 c2) HL) as HP.
  cbn [sm disk_sel] in HP.
  rewrite (disk_symm (x j) (x i)), (disk_symm (x k) (x i)),
          (disk_symm (x k) (x j)) in HP.
  eapply Rle_trans; [exact HP|]. apply Req_le. unfold Witness3.pick3. ring.
Qed.
