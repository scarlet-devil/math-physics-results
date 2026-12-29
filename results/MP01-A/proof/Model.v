Require Export Base Weights.
From Coq Require Export ZArith.
Open Scope R_scope.
(* The coordinate index z stands for the odd frequency 2*z+1. *)
Definition idx (z:Z) : nat := if Z_lt_dec z 0 then Z.to_nat (-1-z) else Z.to_nat z.
Definition cap (m:nat) (u:nat->R) (z:Z) :=
 if lt_dec (idx z) m then u (idx z) else 0.
Definition oddcut m u (z:Z) := if Z_lt_dec z 0 then - cap m u z else cap m u z.
Definition B (i:nat) := 1 / x i.
Definition A (f:nat->R) (i:nat) := B i - E f i.
Definition chi m := cap m (fun _ => 1).
Definition cm m f := oddcut m (C f).
Definition window (m:nat) f (n i:nat) :=
 sm (S (2*i)) (fun j => cm m f (Z.of_nat n - Z.of_nat m - Z.of_nat i + Z.of_nat j)%Z -
                         cm m f (Z.of_nat n + Z.of_nat m - Z.of_nat i + Z.of_nat j)%Z).
Definition Zed m f n := sm m (fun i => E f i * window m f n i).
Definition Corr m f (l:nat) :=
 sm m (fun i => E f i * (cm m f (Z.of_nat l - 1 - Z.of_nat i)%Z -
                         cm m f (Z.of_nat l + Z.of_nat i)%Z)).
Definition ndist (n i:nat) := Z.to_nat (Z.abs (Z.of_nat n-Z.of_nat i)).
Definition act (m:nat) (u:nat->R) (q:nat->R) (n:nat) :=
 sm m (fun i => u i * (q (ndist n i) + q (n+i+1)%nat)).
Lemma idx_pos z : (0<=z)%Z -> idx z=Z.to_nat z.
Proof. unfold idx. destruct (Z_lt_dec z 0); lia. Qed.
Lemma idx_neg z : (z<0)%Z -> idx z=Z.to_nat (-1-z).
Proof. unfold idx. destruct (Z_lt_dec z 0); lia. Qed.
Lemma idx_flip z : idx (-1-z) = idx z.
Proof. unfold idx. repeat destruct Z_lt_dec;lia. Qed.
Lemma cap_in m u z : (idx z < m)%nat -> cap m u z = u (idx z).
Proof. unfold cap; destruct lt_dec; [reflexivity|lia]. Qed.
Lemma cap_out m u z : (m<=idx z)%nat -> cap m u z = 0.
Proof. unfold cap; destruct lt_dec; [lia|reflexivity]. Qed.
Lemma cut_out m u z : (m<=idx z)%nat -> oddcut m u z = 0.
Proof. unfold oddcut; intros H. rewrite cap_out by assumption. destruct Z_lt_dec; lra. Qed.
Lemma cut_in m u z : (idx z<m)%nat -> (0<=z)%Z -> oddcut m u z=u (idx z).
Proof. unfold oddcut; intros. rewrite cap_in by assumption. destruct Z_lt_dec; [lia|reflexivity]. Qed.
Lemma cut_minus m u z : (idx z<m)%nat -> (z<0)%Z -> oddcut m u z= - u (idx z).
Proof. unfold oddcut; intros. rewrite cap_in by assumption. destruct Z_lt_dec; [reflexivity|lia]. Qed.

