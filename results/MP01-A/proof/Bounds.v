Require Export Model.
Open Scope R_scope.
Lemma Elaw f i : E f i * (x i*((x i)^2 + f i + mass))=mass \/ (x i)^2 + f i + mass=0.
Proof. destruct (Req_dec ((x i)^2 + f i + mass) 0);[right;auto|left].
  unfold E. pose proof (xp i); field;lra. Qed.
Lemma exlaw f i : nn f -> E f i*(x i*((x i)^2+f i+mass))=mass.
Proof. intro H. destruct (Elaw f i);[assumption|].
  specialize (H i); unfold mass in *;nra. Qed.
Lemma eb f i : nn f -> 0<=E f i<=mass*w3 i.
Proof. intro H. pose proof (exlaw f i H) as L. specialize (H i).
  pose proof (x_ge i). pose proof (w3eq i). pose proof (weq i). pose proof (w3p i).
  assert (G:0 < x i*((x i)^2+f i+mass)) by (apply Rmult_lt_0_compat;unfold mass;nra).
  split; apply Rmult_le_reg_r with (x i*((x i)^2+f i+mass));try exact G.
  - rewrite L. unfold mass. lra.
  - rewrite L. replace (mass*w3 i*(x i*(x i^2+f i+mass))) with
    (mass*(x i*w3 i)*(x i^2+f i+mass)) by ring. rewrite w3eq.
    pose proof (wp i); unfold mass; nra.
Qed.
Lemma fb f i : nn f -> 0<=F f i<=mass*W i.
Proof. intro H; pose proof (eb f i H); unfold F. pose proof (xp i).
  replace (mass*W i) with (x i*(mass*w3 i)) by (rewrite <- w3eq;ring).
  split; nra. Qed.
Lemma elip f g D i : nn f -> nn g -> 0<=D -> near f g D ->
  Rabs(E f i-E g i)<=D*mass*w3 i.
Proof. intros U V K L. specialize (L i).
  pose proof (exlaw f i U) as Hu. pose proof (exlaw g i V) as Hv.
  pose proof (eb g i V) as Hg. pose proof (x_ge i). specialize (U i).
  assert (A:1<=(x i)^2+f i+mass) by (unfold mass;nra).
  assert (J: (E f i-E g i)*((x i)^2+f i+mass)=(g i-f i)*E g i).
  { apply Rmult_eq_reg_l with (x i); [nra|lra]. }
  apply Rle_trans with (r2:=Rabs((E f i-E g i)*((x i)^2+f i+mass))).
  { rewrite Rabs_mult. pose proof (Rle_abs ((x i)^2+f i+mass)).
    pose proof (Rabs_pos (E f i-E g i)). nra. }
  rewrite J. replace (D*mass*w3 i) with (D*(mass*w3 i)) by ring.
  apply absmul; [rewrite Rabs_minus_sym;exact L|apply nonabs;exact Hg].
Qed.
Lemma flip_bd f g D i : nn f -> nn g -> 0<=D -> near f g D ->
  Rabs(F f i-F g i)<=D*mass*W i.
Proof. intros. unfold F. rewrite <-Rmult_minus_distr_l, Rabs_mult.
  rewrite Rabs_right by (pose proof (xp i);lra).
  pose proof (elip f g D i H H0 H1 H2). pose proof (xp i).
  rewrite <- w3eq. nra. Qed.
Lemma cb f i : nn f -> 0<=C f i<=2.
Proof. intros. unfold C. pose proof (eb f i H).
  pose proof (x_ge i). pose proof (weq i). pose proof (wp i).
  assert (W i<=1) by (assert (1<=(x i)^2) by nra;nra).
  pose proof (fb f i H). unfold F in *. unfold mass in *.
  assert (2/x i*x i=2) by (field;lra). split; nra. Qed.
Lemma cm_bd m f z : nn f -> Rabs(cm m f z)<=2.
Proof. intro H. unfold cm,oddcut,cap. destruct lt_dec.
  - pose proof (cb f (idx z) H). apply abb. destruct Z_lt_dec; lra.
  - destruct Z_lt_dec; apply abb; lra. Qed.
Lemma cm_lip m f g D z : nn f -> nn g -> 0<=D -> near f g D ->
 Rabs (cm m f z-cm m g z)<=D*mass.
Proof. intros. unfold cm,oddcut,cap. destruct lt_dec.
 - set (i:=idx z). pose proof (elip f g D i H H0 H1 H2).
   pose proof (x_ge i);pose proof (weq i);pose proof (wp i).
   assert (W i<=1) by (assert (1<=(x i)^2) by nra;nra).
   pose proof (w3w i). apply abr in H3. unfold C; fold i. unfold mass in *.
   apply abb. destruct Z_lt_dec; nra.
 - unfold mass;apply abb. destruct Z_lt_dec; lra.
Qed.
Lemma win_bd m f n i : nn f -> Rabs(window m f n i)<=4*x i.
Proof.
 intro H. unfold window. replace (4*x i) with (INR(S(2*i))*4).
 - apply sm_bd. intros. replace 4 with (2+2) by ring. apply abssub;apply cm_bd;auto.
 - unfold x. rewrite S_INR,mult_INR. change ((2*INR i+1)*4=4*(2*INR i+1)); ring.
Qed.
Lemma win_lip m f g D n i : nn f -> nn g -> 0<=D -> near f g D ->
 Rabs (window m f n i-window m g n i)<=x i*(D*mass+D*mass).
Proof. intros. unfold window. rewrite <- sm_sub.
 replace (x i) with (INR(S(2*i))) by (rewrite S_INR,mult_INR;unfold x;reflexivity).
 apply sm_bd. intros j Hj.
 match goal with |- Rabs (?a-?b-(?c-?d)) <= _ =>
   replace (a-b-(c-d)) with ((a-c)-(b-d)) by ring end.
 apply abssub;apply cm_lip;auto. Qed.

