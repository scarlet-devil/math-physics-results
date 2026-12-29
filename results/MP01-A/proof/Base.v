From Coq Require Export Reals Lra Lia Psatz.
Open Scope R_scope.
Fixpoint sm (n:nat) (f:nat->R) : R :=
  match n with O => 0 | S k => sm k f + f k end.
Definition x (i:nat) : R := 2 * INR i + 1.
Lemma x_ge i : 1 <= x i.
Proof. unfold x. pose proof (pos_INR i); lra. Qed.
Lemma x_mono i j : (i<=j)%nat -> x i <= x j.
Proof. intro H. apply le_INR in H. unfold x. lra. Qed.
Lemma sm_le n (f g:nat->R) : (forall i, (i<n)%nat -> f i <= g i) -> sm n f <= sm n g.
Proof. induction n; intro H; [apply Rle_refl|]. simpl. apply Rplus_le_compat; [apply IHn; intros; apply H; lia|apply H; lia]. Qed.
Lemma sm_ext n (f g:nat->R) : (forall i, (i<n)%nat -> f i = g i) -> sm n f = sm n g.
Proof. intro H. apply Rle_antisym; apply sm_le; intros; rewrite H by lia; lra. Qed.
Lemma sm_pos n (f:nat->R) : (forall i, (i<n)%nat -> 0 <= f i) -> 0<=sm n f.
Proof. induction n; intro H; [apply Rle_refl|]. simpl. apply Rplus_le_le_0_compat; [apply IHn; intros; apply H; lia|apply H; lia]. Qed.
Lemma sm_const n c : sm n (fun _ => c) = INR n * c.
Proof. induction n; [simpl;ring|]. change (sm n (fun _ => c)+c=INR (S n)*c). rewrite IHn,S_INR. ring. Qed.
Lemma sm_add n (f g:nat->R) : sm n (fun i=> f i + g i) = sm n f + sm n g.
Proof. induction n; simpl; [ring|rewrite IHn;ring]. Qed.
Lemma sm_sub n (f g:nat->R) : sm n (fun i=> f i - g i) = sm n f - sm n g.
Proof. induction n; simpl; [ring|rewrite IHn;ring]. Qed.
Lemma sm_mul n c (f:nat->R) : sm n (fun i=>c*f i) = c * sm n f.
Proof. induction n; simpl; [ring|rewrite IHn;ring]. Qed.
Lemma sm_abs n (f:nat->R) : Rabs (sm n f) <= sm n (fun i=>Rabs(f i)).
Proof. induction n; simpl; [rewrite Rabs_R0; lra|]. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma sm_swap n m (f:nat->nat->R) :
 sm n (fun i=>sm m (fun j=>f i j))=sm m (fun j=>sm n (fun i=>f i j)).
Proof. induction n; simpl; [rewrite sm_const;ring|]. rewrite IHn,sm_add;reflexivity. Qed.
Lemma sm_split n m f : sm (n+m) f=sm n f+sm m (fun i=>f (n+i)%nat).
Proof. induction m; [rewrite Nat.add_0_r;simpl;ring|]. rewrite Nat.add_succ_r. simpl. rewrite IHm;ring. Qed.
Lemma sm_head n f : sm (S n) f=f O+sm n (fun i=>f (S i)).
Proof. induction n; simpl in *; [ring|]. rewrite IHn;ring. Qed.
Lemma sm_unit m u : sm m (fun i=>u i-u (S i)) = u O - u m.
Proof. induction m; simpl; [ring|]. rewrite IHm. ring. Qed.

