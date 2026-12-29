Require Export Boundary.
Open Scope R_scope.
Definition fixY m f := nn f /\ forall i, f i = MapY m f i.
Lemma fix_range m f : large m -> fixY m f -> forall i, (i<m)%nat -> 0<f i<1/8.
Proof. intros L [H P] i I. rewrite P. apply mapped; auto. Qed.
Lemma efloor m f : large m -> fixY m f -> 88/100000 <= E f O.
Proof. intros L J. pose proof (large_nat _ L).
 pose proof (fix_range _ _ L J O ltac:(lia)).
 pose proof (exlaw f O (proj1 J)). pose proof (eb f O (proj1 J)).
 unfold x, mass in H1,H2. simpl in H1. nra. Qed.
Lemma z_ident m f :
 curv m (Zed m f) = sm m (fun i=> E f i * curv m (fun n=>window m f n i)).
Proof. unfold curv,Zed. rewrite <- sm_mul, <- sm_sub, <- sm_add.
 apply sm_ext. intros. ring. Qed.
Lemma z_curvature m f : large m -> fixY m f -> curv m (Zed m f) <= -37/100000.
Proof. intros L P. rewrite z_ident. pose proof (large_nat _ L).
 pose proof (proj1 P) as Hn. pose proof (efloor _ _ L P).
 pose proof (head_curv m f L Hn).
 assert (I: E f O*curv m (fun n=>window m f n O) <= -88/100000) by nra.
 assert (I2 : forall k, (k<m)%nat ->
    E f k * curv m (fun n=>window m f n k) <= (202/25*mass)*w3 k).
 { intros. pose proof (eb f k Hn) as G. pose proof (abr _ _ (curv_win m f k L Hn H2)).
   nra. }
 replace (sm m (fun i=> E f i * curv m (fun n=>window m f n i))) with
 (sm (S (m-1)) (fun i=> E f i * curv m (fun n=>window m f n i))) by (f_equal;lia).
 rewrite sm_head.
 eapply Rle_trans with (r2:= -88/100000+sm (m-1) (fun i=>(202/25*mass)*w3 (S i))).
 - apply Rplus_le_compat;[exact I|apply sm_le;intros; apply I2;lia].
 - rewrite sm_mul. pose proof (sum3 (m-1)). unfold mass;lra.
Qed.
Lemma curvature m f : large m -> fixY m f -> curv m f <= - (1/10000000).
Proof.
 intros L P. pose proof (large_nat _ L).
 pose proof (lead_edge _ L). pose proof (z_curvature _ _ L P).
 assert (A: forall i, (m<=i+3)%nat -> -(37/1000000)<=Rem m f i<=37/1000000)
   by (intros;apply abr;apply rem_edge;try apply P;auto).
 pose proof (A (m-1)%nat ltac:(lia)).
 pose proof (A (m-2)%nat ltac:(lia)).
 pose proof (A (m-3)%nat ltac:(lia)).
 unfold curv in *. destruct P as [N G].
 rewrite (G (m-1)%nat), (G (m-2)%nat), (G (m-3)%nat).
 unfold MapY. repeat destruct lt_dec;try lia; lra.
Qed.
Lemma existence m : large m -> exists f, fixY m f.
Proof. intro L. destruct (box_fix (MapY m) (fun f h=>stable m f L (boxnn _ h))
 (map_lip m)) as [f [H J]]. exists f; split;[apply boxnn|];assumption. Qed.
Lemma uniqueness m f g : large m -> fixY m f -> fixY m g -> forall i,f i=g i.
Proof. intros L [N H] [NN G]. apply (box_unique (MapY m) (map_lip m));try assumption.
 - intro i. rewrite (H i);apply stable;assumption.
 - intro i. rewrite (G i);apply stable;assumption.
Qed.

