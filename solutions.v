(* This file proves the existence and correctness of the solutions found
   in `equations.v`.
   For each of Simple, Custom, Ephemeron, we have two theorems about
   the GC parameters found in the solution:
   1. existence: The parameters can lead to a steady state.
   2. correctness: Any steady state with these parameters must respect
      the corresponding overhead specification.
*)

From Stdlib Require Import Reals.
From Stdlib Require Import Psatz.
Open Scope R_scope.


(* (1) simple case *)

(* Specification of the large-heap mode steady state. *)
Definition ss_simple_large :=
  fun s m L S I M F G O Q =>
       I = 0
    /\ F = M
    /\ G = F + S + I
    /\ s * S = L + F + G
    /\ m * M = L
    /\ O = F + G
    /\ Q = O / L
.

(* Existence of a steady state. *)
Theorem simple_large_ss :
  forall sigma beta : R,
    sigma > 0 ->
    beta > 0 ->

    forall s m : R,
      s = 1 + (2 * sigma + 1) / beta ->
      m = s / sigma ->

      forall L : R,
        L > 0 ->

        exists S I M F G O Q,
          ss_simple_large s m L S I M F G O Q
.

Proof.
  intros sigma beta Hsigma Hbeta s m Hs Hm L HL.
  assert (Hq : (2 * sigma + 1) / beta > 0).
  { apply (Rdiv_pos_pos (2 * sigma + 1) beta).
    - now nra.
    - now assumption. }
  assert (Hsp : s > 0).
  { rewrite Hs. now nra. }
  assert (Hsm1 : s - 1 > 0).
  { rewrite Hs. now nra. }
  assert (Hm0 : m > 0).
  { rewrite Hm. apply (Rdiv_pos_pos s sigma).
    - now assumption.
    - now assumption. }
  assert (Hmne : m <> 0).
  { now nra. }
  assert (Hsm1ne : s - 1 <> 0).
  { now nra. }
  assert (HLne : L <> 0).
  { now nra. }
  set (M0 := L / m).
  set (S0 := (L + 2 * M0) / (s - 1)).
  exists S0.
  exists 0.
  exists M0.
  exists M0.
  exists (M0 + S0).
  exists (2 * M0 + S0).
  exists ((2 * M0 + S0) / L).
  repeat split.
  all: (unfold S0; unfold M0; now field).
Qed. (* QED *)

(* Correctness of the steady states. *)
Theorem simple_large_ovh :
  forall sigma beta,
    sigma > 0 ->
    beta > 0 ->

    forall s m,
      s = 1 + (2 * sigma + 1) / beta ->
      m = s / sigma ->

      forall L,
        L > 0 ->

        forall S I M F G O Q,
          ss_simple_large s m L S I M F G O Q
          -> Q = beta
.
Proof.
  intros sigma beta Hsigma Hbeta s m Hs Hm L HL S I M F G O Q H.
  destruct H as [HI [HF [HG [HsS [HmM [HO HQ]]]]]].
  assert (Hbne : beta <> 0) by nra.
  assert (Hsne : sigma <> 0) by nra.
  assert (HLne : L <> 0) by nra.
  assert (Hq : (2 * sigma + 1) / beta > 0).
  { apply (Rdiv_pos_pos (2 * sigma + 1) beta).
    - now nra.
    - now assumption. }
  assert (Hsm1 : s - 1 > 0).
  { rewrite Hs. now nra. }
  assert (Hsrel : beta * (s - 1) = 2 * sigma + 1).
  { rewrite Hs. replace (1 + (2*sigma+1)/beta - 1) with ((2*sigma+1)/beta) by now ring. now field. }
  assert (HsS2 : s * S = L + 2 * M + S).
  { replace (F + G) with (M + (M + S)) in HsS by now nra. now nra. }
  assert (HsS3 : (s - 1) * S = L + 2 * M) by nra.
  assert (Hsm : s * M = sigma * L).
  { assert (H1 : sigma * m = s). { rewrite Hm. now field. }
    rewrite <- H1.
    replace ((sigma * m) * M) with (sigma * (m * M)) by now ring.
    rewrite HmM.
    now nra. }
  assert (HQ2 : Q = (2 * M + S) / L).
  { rewrite HO in HQ. replace (F + G) with (2*M+S) in HQ by now nra. now nra. }
  assert (Hlhs : (2 * M + S) * (s - 1) = L + 2 * M * s).
  { replace ((2*M+S)*(s-1)) with (2*M*(s-1) + S*(s-1)) by now ring.
    replace (S*(s-1)) with ((s-1)*S) by now ring.
    rewrite HsS3. now ring. }
  assert (Hmid : L + 2 * M * s = L * (2 * sigma + 1)).
  { replace (2*M*s) with (2*(s*M)) by now ring. rewrite Hsm. now ring. }
  assert (Hrhs : beta * L * (s - 1) = L * (2 * sigma + 1)).
  { replace (beta*L*(s-1)) with (L*(beta*(s-1))) by now ring. rewrite Hsrel. now ring. }
  assert (Hcore : 2 * M + S = beta * L).
  { apply (Rmult_eq_reg_r (s-1) (2*M+S) (beta*L)).
    - rewrite Hlhs, Hmid. rewrite <- Hrhs. now ring.
    - now nra. }
  rewrite HQ2.
  rewrite Hcore.
  now field.
Qed. (* QED *)


(* (2) custom case *)

(* Specification of the large-heap mode steady state. *)
Definition ss_custom_large :=
  fun s s' m m' L e' S S' I I' M M' F F' G G' O O' Od Qd =>
       S' = e'*S
    /\ I = 0
    /\ I' = 0
    /\ M' = e'*M
    /\ F = M
    /\ F' = M'
    /\ G = F + S + I
    /\ G' = F' + S' + I'
    /\ s * S + s' * S' = L + F + G
    /\ m * M + m' * M' = L
    /\ O = F + G
    /\ O' = F' + G'
    /\ Od = O + O'
    /\ Qd = Od / L
.

(* Existence of a steady state. *)
Theorem custom_large_ss :
  forall sigma beta,
    sigma > 0 ->
    beta > 0 ->

    forall s s' m m',
      s = 1 + (2 * sigma + 1) / beta ->
      s' = (2 * sigma + 1) / beta ->
      m = s / sigma ->
      m' = s' / sigma ->

      forall L e' : R,
        L > 0 ->
        e' >= 0 ->

          exists S S' I I' M M' F F' G G' O O' Od Qd,
            ss_custom_large s s' m m' L e'
                            S S' I I' M M' F F' G G' O O' Od Qd
.
Proof.
  intros sigma beta Hsigma Hbeta s s' m m' Hs Hsp Hm Hmp L e' HL Hep.
  assert (Hq : (2 * sigma + 1) / beta > 0).
  { apply (Rdiv_pos_pos (2 * sigma + 1) beta).
    - now nra.
    - now assumption. }
  assert (Hs1 : s > 1). { rewrite Hs. now nra. }
  assert (Hs0 : s > 0). { now nra. }
  assert (Hsp0 : s' > 0). { rewrite Hsp. now nra. }
  assert (Hm0 : m > 0). { rewrite Hm. apply (Rdiv_pos_pos s sigma).
    - now assumption.
    - now assumption. }
  assert (Hmp0 : m' > 0). { rewrite Hmp. apply (Rdiv_pos_pos s' sigma).
    - now assumption.
    - now assumption. }
  assert (Hmem : m + e' * m' > 0). { now nra. }
  assert (Hmem0 : m + e' * m' <> 0). { now nra. }
  assert (Hsse : s + e' * s' - 1 > 0). { now nra. }
  assert (Hsse0 : s + e' * s' - 1 <> 0). { now nra. }
  set (M0 := L / (m + e' * m')).
  set (S0 := (L + 2 * M0) / (s + e' * s' - 1)).
  exists S0.
  exists (e' * S0).
  exists 0.
  exists 0.
  exists M0.
  exists (e' * M0).
  exists M0.
  exists (e' * M0).
  exists (M0 + S0).
  exists (e' * M0 + e' * S0).
  exists (2 * M0 + S0).
  exists (e' * (2 * M0 + S0)).
  exists ((1 + e') * (2 * M0 + S0)).
  exists (((1 + e') * (2 * M0 + S0)) / L).
  repeat split.
  all: (now ring || (unfold S0; unfold M0; now field)).
Qed. (* QED *)

(* Correctness of the steady states. *)
Theorem custom_large_ovh :
  forall sigma beta,
    sigma > 0 ->
    beta > 0 ->

    forall s s' m m',
      s = 1 + (2 * sigma + 1) / beta ->
      s' = (2 * sigma + 1) / beta ->
      m = s / sigma ->
      m' = s' / sigma ->

      forall L e',
        L > 0 ->
        e' >= 0 ->

          forall S S' I I' M M' F F' G G' O O' Od Qd,
            ss_custom_large s s' m m' L e'
                            S S' I I' M M' F F' G G' O O' Od Qd
            -> Qd = beta
.
Proof.
  intros sigma beta Hsigma Hbeta s s' m m' Hs Hsp Hm Hmp L e' HL Hep
       S S' I I' M M' F F' G G' O O' Od Qd H.
  destruct H as [HS' [HI [HI' [HM' [HF [HF' [HG [HG' [HsS [HmM [HO [HO' [HOd HQd]]]]]]]]]]]]].
  assert (Hbne : beta <> 0) by nra.
  assert (Hsne : sigma <> 0) by nra.
  assert (HLne : L <> 0) by nra.
  assert (Hrel : beta * (s + e' * s' - 1) = (1 + e') * (2 * sigma + 1)).
  { rewrite Hs, Hsp.
    now field. }
  assert (HsSkey : (s + e' * s' - 1) * S = L + 2 * M).
  { subst I. subst F. subst G.
    assert (H1 : (s + e'*s' - 1) * S = s*S + s'*S' - S).
    { replace ((s + e'*s' - 1) * S) with (s*S + s'*(e'*S) - S) by (now ring).
      replace (s'*(e'*S)) with (s'*S') by (rewrite <- HS'; now ring).
      now ring. }
    rewrite H1.
    rewrite HsS.
    now ring. }
  assert (HmMkey : M * (m + e' * m') = L).
  { replace (M * (m + e'*m')) with (m*M + m'*(e'*M)) by (now ring).
    replace (m'*(e'*M)) with (m'*M') by (rewrite <- HM'; now ring).
    now nra. }
  assert (Hsum : s + e' * s' = sigma * (m + e' * m')).
  { assert (H1 : s = m * sigma). { rewrite Hm. now field. }
    assert (H2 : s' = m' * sigma). { rewrite Hmp. now field. }
    rewrite H1, H2.
    now ring. }
  assert (Hcore1 : (s + e' * s' - 1) * (2 * M + S) = L * (2 * sigma + 1)).
  { now nra. }
  assert (Hcore2 : (1 + e') * (2 * M + S) = beta * L).
  { apply (Rmult_eq_reg_r (2*sigma+1) ((1+e')*(2*M+S)) (beta*L)).
    - replace ((1+e')*(2*M+S)*(2*sigma+1)) with ((1+e')*(2*sigma+1)*(2*M+S)) by now ring.
      replace ((1+e')*(2*sigma+1)) with (beta*(s+e'*s'-1)) by (rewrite <- Hrel; now ring).
      replace (beta*(s+e'*s'-1)*(2*M+S)) with (beta*((s+e'*s'-1)*(2*M+S))) by now ring.
      rewrite Hcore1.
      now ring.
    - now nra. }
  assert (HO2 : Od = (1 + e') * (2 * M + S)).
  { now nra. }
  rewrite HQd.
  rewrite HO2.
  rewrite Hcore2.
  now field.
Qed. (* QED *)


(* (3) Ephemeron case *)

(* Specification of the large-heap mode steady state. *)
Definition ss_ephe_large :=
  fun s s' m m' w w' L L'' e' e''
      S S' S'' I I' M M' M'' W W' W''
      F F' F'' G G' O O' Od Qd =>
       S' = e' * S
    /\ S'' = e'' * S
    /\ I = 0
    /\ I' = 0
    /\ M' = e' * M
    /\ M'' = e'' * M
    /\ W' = e' * W
    /\ W'' = e'' * W
    /\ F = M + W
    /\ F' = M' + W'
    /\ F'' = M'' + W''
    /\ G = F + S + I
    /\ G' = F' + S' + I'
    /\ s * S + s' * S' = L + F + G
    /\ m * M + m' * M' = L
    /\ w * W + w' * W' = L'' + M''
    /\ O = F + G
    /\ O' = F' + G'
    /\ Od = O + O'
    /\ Qd = Od / L
.

(* Existence of a steady state. *)
Theorem ephe_large_ss :
  forall sigma gamma beta beta'',
    sigma > 0 ->
    gamma > 0 ->
    beta > 0 ->
    beta'' >= 0 ->

    forall s s' m m' w w',
      s = 1 + (2 * sigma + 1) / beta ->
      s' = (2 * sigma + 1) / beta ->
      m = s / sigma ->
      m' = s' / sigma ->
      w = 2 * s / gamma ->
      w' = 2 * s' / gamma ->

      forall L L'' e' e'',
        L > 0 ->
        L'' >= 0 ->
        L'' <= L ->
        e' >= 0 ->
        e'' >= 0 ->
        e'' <= 1 ->

        exists I I' M M' M'' S S' S'' W W' W''
                F F' F'' G G' O O' Od Qd,
          ss_ephe_large s s' m m' w w' L L'' e' e''
                        S S' S'' I I' M M' M'' W W' W''
                        F F' F'' G G' O O' Od Qd
.
Proof.
  intros sigma gamma beta beta'' Hsigma Hgamma Hbeta Hbeta''
       s s' m m' w w' Hs Hsp Hm Hmp Hw Hwp
       L L'' e' e'' HL HL'' HLle Hep Hep''.
  assert (Hq : (2 * sigma + 1) / beta > 0).
  { apply (Rdiv_pos_pos (2 * sigma + 1) beta).
    - now nra.
    - now assumption. }
  assert (Hs1 : s > 1). { rewrite Hs. now nra. }
  assert (Hs0 : s > 0). { now nra. }
  assert (Hsp0 : s' > 0). { rewrite Hsp. now nra. }
  assert (Hm0 : m > 0).
  { rewrite Hm. apply (Rdiv_pos_pos s sigma).
    - now assumption.
    - now assumption. }
  assert (Hmp0 : m' > 0).
  { rewrite Hmp. apply (Rdiv_pos_pos s' sigma).
    - now assumption.
    - now assumption. }
  assert (Hw0 : w > 0).
  { rewrite Hw. apply (Rdiv_pos_pos (2 * s) gamma).
    - now nra.
    - now assumption. }
  assert (Hwp0 : w' > 0).
  { rewrite Hwp. apply (Rdiv_pos_pos (2 * s') gamma).
    - now nra.
    - now assumption. }
  assert (Hmem0 : m + e' * m' <> 0). { now nra. }
  assert (Hwsum0 : w + e' * w' <> 0). { now nra. }
  assert (Hsse0 : s + e' * s' - 1 <> 0). { now nra. }
  set (M0 := L / (m + e' * m')).
  set (W0 := (L'' + e'' * M0) / (w + e' * w')).
  set (S0 := (L + 2 * M0 + 2 * W0) / (s + e' * s' - 1)).
  exists 0.
  exists 0.
  exists M0.
  exists (e' * M0).
  exists (e'' * M0).
  exists S0.
  exists (e' * S0).
  exists (e'' * S0).
  exists W0.
  exists (e' * W0).
  exists (e'' * W0).
  exists (M0 + W0).
  exists (e' * M0 + e' * W0).
  exists (e'' * M0 + e'' * W0).
  exists (M0 + W0 + S0).
  exists (e' * M0 + e' * W0 + e' * S0).
  exists (2 * M0 + 2 * W0 + S0).
  exists (e' * (2 * M0 + 2 * W0 + S0)).
  exists ((1 + e') * (2 * M0 + 2 * W0 + S0)).
  exists (((1 + e') * (2 * M0 + 2 * W0 + S0)) / L).
  repeat split.
  all: (now ring || (unfold S0; unfold W0; unfold M0; now field)).
Qed. (* QED *)

(* Correctness of the steady states. *)
Theorem ephe_large_ovh :
  forall sigma beta beta'',
    sigma > 0 ->
    beta > 0 ->
    beta'' > 0 ->

    forall s s' m m' gamma w w',
      s = 1 + (2 * sigma + 1) / beta ->
      s' = (2 * sigma + 1) / beta ->
      m = s / sigma ->
      m' = s' / sigma ->
      gamma = beta'' * (2*sigma + 1) * m / beta / (m+1) ->
      w = 2 * s / gamma ->
      w' = 2 * s' / gamma ->

      forall L L'' e' e'',
        L > 0 ->
        L'' >= 0 ->
        L'' <= L ->
        e' >= 0 ->
        e'' >= 0 ->
        e'' <= 1 ->

        forall I I' M M' M'' S S' S'' W W' W''
               F F' F'' G G' O O' Od Qd,
          ss_ephe_large s s' m m' w w' L L'' e' e''
                        S S' S'' I I' M M' M'' W W' W''
                        F F' F'' G G' O O' Od Qd
          -> beta <= Qd /\ Qd <= beta + beta''
.
Proof.
Admitted. (* TODO *)
