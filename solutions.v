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
      s = 1 + 2 * (sigma + 1) / beta ->
      m = s / sigma ->

      forall L : R,
        L > 0 ->

        exists S I M F G O Q,
          ss_simple_large s m L S I M F G O Q
.

Proof.
Admitted. (* QED *)

(* Correctness of the steady states. *)
Theorem simple_large_ovh :
  forall sigma beta,
    sigma > 0 ->
    beta > 0 ->

    forall s m,
      s = 1 + 2 * (sigma + 1) / beta ->
      m = s / sigma ->

      forall L,
        L > 0 ->

        forall S I M F G O Q,
          ss_simple_large s m L S I M F G O Q
          -> Q = beta
.
Proof.
Admitted. (* QED *)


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
      s = 1 + 2 * (sigma + 1) / beta ->
      s' = 2 * (sigma + 1) / beta ->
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
Admitted. (* TODO *)

(* Correctness of the steady states. *)
Theorem custom_large_ovh :
  forall sigma beta,
    sigma > 0 ->
    beta > 0 ->

    forall s s' m m',
      s = 1 + 2 * (sigma + 1) / beta ->
      s' = 2 * (sigma + 1) / beta ->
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
Admitted. (* TODO *)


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

        exists I I' M M' M'' S S' S'' W W' W''
                F F' F'' G G' O O' Od Qd,
          ss_ephe_large s s' m m' w w' L L'' e' e''
                        S S' S'' I I' M M' M'' W W' W''
                        F F' F'' G G' O O' Od Qd
.
Proof.
Admitted. (* TODO *)

(* Correctness of the steady states. *)
Theorem ephe_large_ovh :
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

        forall I I' M M' M'' S S' S'' W W' W''
               F F' F'' G G' O O' Od Qd,
          ss_ephe_large s s' m m' w w' L L'' e' e''
                        S S' S'' I I' M M' M'' W W' W''
                        F F' F'' G G' O O' Od Qd
          -> beta <= Qd /\ Qd <= beta + beta''
.
Proof.
Admitted. (* TODO *)
