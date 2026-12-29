Require Export Bounds Free Banach.
Open Scope R_scope.
(* The factor k in k*s has been shared between the three factors.
   The equality with the direct cube is checked separately. *)
Definition Q m f l := q0 m l - Corr m f l.
Definition Rem m f n := act m (F f) (Q m f) n.
Definition Leading m n := tail m (m-1-n)%nat + tail m (m+n)%nat.
Definition MapY m f (n:nat) :=
  if lt_dec n m then (Leading m n + Zed m f n + Rem m f n)/100 else 0.
Definition large m := 1000000000000 <= INR m.
Lemma large_nat m : large m -> (100<=m)%nat.
Proof.
  unfold large;intros. apply INR_le. assert(K:INR 100=100).
  { replace 100%nat with (10*10)%nat by reflexivity.
    rewrite mult_INR. simpl; lra. } lra.
Qed.
Lemma sum_w2 n (f:nat->R) b : 0<=b -> (forall i,(i<n)%nat -> Rabs(f i)<=b*W i) ->
  Rabs(sm n f)<=b*2.
Proof. intros. eapply Rle_trans;[apply sm_w; eauto|]. pose proof (sumW n); nra. Qed.
Lemma zbd m f n : nn f -> Rabs (Zed m f n)<= 8*mass.
Proof. intros. unfold Zed. replace (8*mass) with (4*mass*2) by ring.
 apply sum_w2;[unfold mass;lra|]. intros i _.
 pose proof (eb f i H).
 replace (4*mass*W i) with (mass*w3 i*(4*x i)) by (rewrite <- w3eq;ring).
 apply absmul;[apply nonabs|apply win_bd];assumption. Qed.
Lemma cbd m f l : nn f -> Rabs (Corr m f l)<=8*mass.
Proof. intros. unfold Corr. replace (8*mass) with (4*mass*2) by ring.
 apply sum_w2;[unfold mass;lra|]. intros i _.
 pose proof (eb f i H). pose proof (w3w i).
 replace (4*mass*W i) with (mass*W i*(2+2)) by ring.
 apply absmul;[apply nonabs; unfold mass in *;lra|apply abssub;apply cm_bd; assumption]. Qed.
Lemma qbd m f l : nn f -> Rabs(Q m f l)<=5.
Proof. intro H. unfold Q. pose proof (abr _ _ (cbd m f l H)).
 assert (-4<=q0 m l<=4) by (destruct l; [pose proof (q0_zero m)|pose proof (q0_bound m (S l) (Nat.lt_0_succ l))];lra).
 apply abb. unfold mass in *. lra. Qed.
Lemma rembd m f n : nn f -> Rabs(Rem m f n)<=20*mass.
Proof. intros. unfold Rem, act. replace (20*mass) with (10*mass*2) by ring.
 apply sum_w2;[unfold mass;lra|]. intros i _.
 replace (10*mass*W i) with (mass*W i*(5+5)) by ring.
 apply absmul;[apply nonabs; apply fb|apply absadd;apply qbd]; assumption. Qed.
Lemma boxnn f : box f -> nn f.
Proof. intros H i; apply H. Qed.
Lemma mapped m f : large m -> nn f -> forall n, (n<m)%nat -> 0<MapY m f n<1/8.
Proof. intros L N n nm. unfold MapY. destruct lt_dec;[|lia]. unfold Leading.
 pose proof (tail_bound m (m-1-n) L).
 pose proof (tail_bound m (m+n) L).
 assert (T:1/16<=tail m (m-1-n)) by (apply tail_lower;[exact L|lia]).
 pose proof (abr _ _ (zbd m f n N)). pose proof (abr _ _ (rembd m f n N)).
 unfold mass in *;lra. Qed.
Lemma stable m f : large m -> nn f -> box (MapY m f).
Proof. intros L N n. destruct (lt_dec n m). 
 - pose proof (mapped _ _ L N n l); lra.
 - unfold MapY. destruct lt_dec;[lia|lra]. Qed.
Lemma prodchg a b c d A B C D :
 Rabs(a-c)<=A -> Rabs b<=B -> Rabs c<=C -> Rabs(b-d)<=D ->
 Rabs(a*b-c*d)<=A*B+C*D.
Proof. intros. replace (a*b-c*d) with ((a-c)*b+c*(b-d)) by ring.
 apply absadd; apply absmul;auto. Qed.
Lemma zlip m f g D n : nn f -> nn g -> 0<=D -> near f g D ->
 Rabs (Zed m f n-Zed m g n)<=D/50.
Proof. intros U V K L. unfold Zed; rewrite <- sm_sub.
 replace (D/50) with ((D/100)*2) by field.
 apply sum_w2;[lra|]. intros i _.
 eapply Rle_trans;[eapply prodchg;[apply elip; eauto|apply win_bd;exact U|apply nonabs;apply eb;exact V|apply win_lip; eauto]|].
 replace (D*mass*w3 i*(4*x i)+mass*w3 i*(x i*(D*mass+D*mass))) with
  ((D*mass*4+mass*(D*mass+D*mass))*(x i*w3 i)) by ring.
 rewrite w3eq. pose proof (wp i). unfold mass. nra. Qed.
Lemma qlip m f g D l : nn f -> nn g -> 0<=D -> near f g D ->
 Rabs (Q m f l-Q m g l)<=D/50.
Proof. intros U V K L. unfold Q; replace (q0 m l-Corr m f l-(q0 m l-Corr m g l)) with
  (- (Corr m f l-Corr m g l)) by ring. rewrite Rabs_Ropp. unfold Corr; rewrite <- sm_sub.
 replace (D/50) with ((D/100)*2) by field.
 apply sum_w2;[lra|]. intros i _.
 eapply Rle_trans;[eapply prodchg;[apply elip; eauto|apply abssub;apply cm_bd;exact U|apply nonabs;apply eb;exact V|]|].
 - match goal with |- Rabs (?a-?b-(?c-?d)) <= _ =>
   replace (a-b-(c-d)) with ((a-c)-(b-d)) by ring end.
   apply abssub;apply cm_lip; eauto.
 - pose proof (w3w i). pose proof (w3p i). unfold mass; nra. Qed.
Lemma rlip m f g D n : nn f -> nn g -> 0<=D -> near f g D ->
 Rabs (Rem m f n-Rem m g n)<=D/20.
Proof. intros U V K L. unfold Rem,act. rewrite <- sm_sub.
 replace (D/20) with ((D/40)*2) by field.
 apply sum_w2;[lra|]. intros i _.
 eapply Rle_trans;[eapply prodchg;[apply flip_bd; eauto|apply absadd; apply qbd;exact U|apply nonabs;apply fb;exact V|]|].
 - match goal with |- Rabs (?a+?b-(?c+?d)) <= _ =>
   replace (a+b-(c+d)) with ((a-c)+(b-d)) by ring end.
   apply absadd;apply qlip;eauto.
 - pose proof (wp i). unfold mass;nra. Qed.
Lemma map_lip m f g D : box f -> box g -> 0<=D -> near f g D ->
 forall i,Rabs(MapY m f i-MapY m g i)<=D/2.
Proof. intros U V K L i. unfold MapY. destruct lt_dec.
 - pose proof (abr _ _ (zlip m f g D i (boxnn _ U) (boxnn _ V) K L)).
   pose proof (abr _ _ (rlip m f g D i (boxnn _ U) (boxnn _ V) K L)).
   apply abb; lra.
 - apply abb; lra.
Qed.

