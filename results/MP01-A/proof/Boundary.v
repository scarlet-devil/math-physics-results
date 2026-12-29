Require Export Remainder.
Open Scope R_scope.
(* The first difference of each shifted finite sum leaves just its ends. *)
Lemma slide (a:Z) (h:Z->R) k :
 sm (S k) (fun j=>h (a+1+Z.of_nat j)%Z) -
 sm (S k) (fun j=>h (a+Z.of_nat j)%Z) =
 h (a+1+Z.of_nat k)%Z - h a.
Proof.
 replace (sm (S k) (fun j=>h (a+Z.of_nat j)%Z)) with
   (h a+sm k (fun j=>h (a+1+Z.of_nat j)%Z)).
 - cbn [sm]. ring.
 - rewrite sm_head. replace (a+Z.of_nat O)%Z with a by lia.
   f_equal. apply sm_ext. intros. f_equal;lia.
Qed.

Lemma small_right m f z : large m -> nn f -> (Z.of_nat m-3<=z)%Z ->
  Rabs (cm m f z)<=1/50.
Proof.
 intros L H K. pose proof (large_nat _ L).
 unfold cm,oddcut,cap. destruct Z_lt_dec;[lia|].
 destruct lt_dec;[|apply abb;lra].
 set (i:=idx z). assert ((90<=i)%nat) by (unfold i;rewrite idx_pos by lia;lia).
 pose proof (x_mono _ _ H1) as T. assert (P : 100 <= x i).
 { unfold x in T. unfold x. simpl in T. lra. }
 apply nonabs. split;[apply cb;auto|]. unfold C. pose proof (eb f i H).
 assert (K1:2/x i*x i=2) by (field;lra). nra.
Qed.
Lemma slide_win m f n i : large m -> nn f -> (m<=n+3)%nat -> (i<m)%nat ->
 Rabs(window m f (S n) i-window m f n i)<=101/25.
Proof.
 intros L H K I. unfold window. rewrite !sm_sub.
 set (a:=(Z.of_nat n-Z.of_nat m-Z.of_nat i)%Z).
 set (b:=(Z.of_nat n+Z.of_nat m-Z.of_nat i)%Z).
 replace (Z.of_nat (S n)-Z.of_nat m-Z.of_nat i)%Z with (a+1)%Z by (unfold a;lia).
 replace (Z.of_nat (S n)+Z.of_nat m-Z.of_nat i)%Z with (b+1)%Z by (unfold b;lia).
 match goal with |- Rabs (?u-?v-(?p-?q)) <= _ =>
   replace (u-v-(p-q)) with ((u-p)-(v-q)) by ring end.
 rewrite !slide. replace (101/25) with ((2+2)+(1/50+1/50)) by field.
 apply abssub; apply abssub; try (apply small_right;[exact L|exact H|unfold b;lia]);apply cm_bd;auto.
Qed.
Definition curv (m:nat) (u:nat->R) :=
  u (m-1)%nat-2*u (m-2)%nat+u (m-3)%nat.
Lemma curv_win m f i : large m -> nn f -> (i<m)%nat ->
 Rabs (curv m (fun n=>window m f n i))<=202/25.
Proof.
 intros L H I. pose proof (large_nat _ L).
 pose proof (abr _ _ (slide_win m f (m-3)%nat i L H ltac:(lia) I)) as P.
 pose proof (abr _ _ (slide_win m f (m-2)%nat i L H ltac:(lia) I)) as Q1.
 replace (S (m-3)) with (m-2)%nat in P by lia.
 replace (S (m-2)) with (m-1)%nat in Q1 by lia.
 apply abb. unfold curv;lra.
Qed.
Lemma win_main m f j : large m -> (j<3)%nat ->
 window m f (m-1-j)%nat O= -C f j.
Proof.
 intros L J. pose proof (large_nat _ L). unfold window.
 change (0 + (cm m f (Z.of_nat (m-1-j)-Z.of_nat m-Z.of_nat 0+Z.of_nat 0)%Z -
   cm m f (Z.of_nat (m-1-j)+Z.of_nat m-Z.of_nat 0+Z.of_nat 0)%Z) = -C f j).
 unfold cm. rewrite cut_minus; [|rewrite idx_neg by lia;lia|lia].
 rewrite cut_out;[|rewrite idx_pos by lia;lia].
 rewrite idx_neg by lia.
 match goal with |- context[Z.to_nat ?z] => replace (Z.to_nat z) with j by lia end. ring.
Qed.
Lemma head_curv m f : large m -> nn f ->
 curv m (fun n=>window m f n O)<= -1.
Proof.
 intros L H. unfold curv.
 pose proof (win_main m f 0%nat L ltac:(lia)) as U.
 pose proof (win_main m f 1%nat L ltac:(lia)) as V.
 pose proof (win_main m f 2%nat L ltac:(lia)) as W2.
 pose proof (large_nat _ L).
 replace (m-1-0)%nat with (m-1)%nat in U by lia.
 replace (m-1-1)%nat with (m-2)%nat in V by lia.
 replace (m-1-2)%nat with (m-3)%nat in W2 by lia.
 rewrite U,V,W2. unfold C.
 pose proof (eb f 0%nat H). pose proof (eb f 1%nat H). pose proof (eb f 2%nat H).
 unfold mass,w3,W,x in *. simpl in H1,H2,H3 |- *. lra.
Qed.

