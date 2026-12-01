From Stdlib Require Import Reals.
From Stdlib Require Import Psatz.
Open Scope R_scope.

Theorem custom_large_solution :
  forall (sigma beta : R),
    sigma <> 0 ->
    beta <> 0 ->
    forall (L e' I I' : R),
      L <> 0 ->
      e' >= 0 ->
      I = 0 ->
      I' = 0 ->
      forall (s s' m m' : R),
        s > 0 ->
        s = m * sigma ->
        s' > 0 ->
        s' = m' * sigma ->
        (exists (M M' S S' F F' G G' O O' Od Qd : R),
             Qd = beta
          /\ S' = e'*S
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
        )
        <-> s + e'*s' = 1+(2*sigma+1)/beta + e'*(2*sigma+1)/beta
.
Proof.
  intros sigma beta Hsigma Hbeta L e' I I' HL Hep HI HIp s s' m m' Hsp Hs Hsp2 Hs1.
  split.
  - (* Forward direction *)
    intros Hx.
    destruct Hx as [M hM].
    destruct hM as [M' hMp].
    destruct hMp as [S hS].
    destruct hS as [S' hSp].
    destruct hSp as [F hF].
    destruct hF as [F' hFp].
    destruct hFp as [G hG].
    destruct hG as [G' hGp].
    destruct hGp as [O hO].
    destruct hO as [O' hOp].
    destruct hOp as [Od hOd].
    destruct hOd as [Qd hQd].
    destruct hQd as [Hqb r1].
    destruct r1 as [HS' r2].
    destruct r2 as [HM' r3].
    destruct r3 as [HF r4].
    destruct r4 as [HF' r5].
    destruct r5 as [HG r6].
    destruct r6 as [HG' r7].
    destruct r7 as [HsS r8].
    destruct r8 as [HmM r9].
    destruct r9 as [HO r10].
    destruct r10 as [HO' r11].
    destruct r11 as [HOd HqL].
    subst I I' M' S' F F' G G' O O' Od Qd.
    assert (HC : (m + e'*m') * M = L).
    { replace (m*M + m'*(e'*M)) with ((m + e'*m')*M) in HmM by ring. now assumption. }
    assert (HD : s + e'*s' = (m + e'*m')*sigma).
    { rewrite Hs. rewrite Hs1. now ring. }
    assert (HM : M*(s + e'*s') = L*sigma).
    { rewrite HD. replace (M*((m + e'*m')*sigma)) with ((m + e'*m')*M*sigma) by ring. rewrite HC. now ring. }
    assert (HS : (s + e'*s')*S = L + 2*M + S).
    { replace (s*S + s'*(e'*S)) with ((s + e'*s')*S) in HsS by ring. replace (L + M + (M + S + 0)) with (L + 2*M + S) in HsS by ring. now assumption. }
    assert (HA : (1 + e')*(2*M + S) = beta*L).
    { replace (M + (M + S + 0) + (e' * M + (e' * M + e' * S + 0))) with ((1 + e')*(2*M + S)) in HqL by ring.
      replace ((1 + e')*(2*M + S)) with ((1 + e')*(2*M + S)/L*L).
      2: { now field. }
      rewrite <- HqL. now ring. }
    assert (HB1 : L*((1 + e')*(2*sigma + 1) + beta) = beta*L*(s + e'*s')).
    { assert (H2 : (1 + e')*(2*M + S)*(s + e'*s') = beta*L*(s + e'*s')).
      { rewrite <- HA. now ring. }
      replace ((1 + e')*(2*M + S)*(s + e'*s')) with ((1 + e')*(2*M*(s + e'*s') + S*(s + e'*s'))) in H2 by ring.
      replace (2*M*(s + e'*s')) with (2*(M*(s + e'*s'))) in H2 by ring.
      rewrite HM in H2.
      replace (S*(s + e'*s')) with (L + 2*M + S) in H2 by (rewrite <- HS; now ring).
      replace ((1 + e')*(2*(L * sigma) + (L + 2 * M + S))) with ((1 + e')*L*(2 * sigma + 1) + (1 + e')*(2 * M + S)) in H2 by ring.
      replace ((1 + e')*(2*M + S)) with (beta*L) in H2 by (rewrite HA; now ring).
      replace ((1 + e')*L*(2*sigma + 1) + beta*L) with (L*((1 + e')*(2*sigma + 1) + beta)) in H2 by ring.
      now assumption. }
    assert (HB : beta*(s + e'*s') = (1 + e')*(2*sigma + 1) + beta).
    { apply (Rmult_eq_reg_l L (beta*(s + e'*s')) ((1 + e')*(2*sigma + 1) + beta)).
      2: { assumption. }
      rewrite HB1.
      now ring. }
    apply (Rmult_eq_reg_l beta (s + e'*s') (1 + (2*sigma+1)/beta + e'*(2*sigma+1)/beta)).
    2: { assumption. }
    rewrite HB.
    field_simplify. 2: { assumption. }
    now ring.
  - (* Backward direction: exhibit explicit witnesses. *)
    intros Heq.
    assert (Hsse : s + e'*s' <> 0) by nra.
    assert (H1ep : 1 + e' <> 0) by nra.
    assert (Hmme : (m + e'*m')*sigma = s + e'*s') by (rewrite Hs; rewrite Hs1; now ring).
    assert (Hmme0 : m + e'*m' <> 0).
    { intros Hc. apply Hsse. rewrite <- Hmme. rewrite Hc. now ring. }
    assert (HBb : (s + e'*s')*beta = (1 + e')*(2*sigma + 1) + beta) by (rewrite Heq; now field).
    set (M0 := L / (m + e'*m')).
    set (M1 := e' * M0).
    set (S0 := beta*L/(1 + e') - 2*L/(m + e'*m')).
    set (S1 := e' * S0).
    exists M0.
    exists M1.
    exists S0.
    exists S1.
    exists M0.
    exists M1.
    exists (M0 + S0 + I).
    exists (M1 + S1 + I').
    exists (M0 + (M0 + S0 + I)).
    exists (M1 + (M1 + S1 + I')).
    exists ((M0 + (M0 + S0 + I)) + (M1 + (M1 + S1 + I'))).
    exists beta.
    repeat split.
    + (* C8: s*S0 + s'*S1 = L + M0 + (M0 + S0 + I) *)
      subst I I'.
      unfold S1. unfold M1. unfold S0. unfold M0.
      rewrite Hs.
      rewrite Hs1.
      assert (HBb2 : (m + e'*m')*sigma*beta = (1 + e')*(2*sigma + 1) + beta).
      { rewrite Hs in HBb. rewrite Hs1 in HBb. now nra. }
      replace ((m * sigma) * (beta * L / (1 + e') - 2 * L / (m + e' * m')) + (m' * sigma) * (e' * (beta * L / (1 + e') - 2 * L / (m + e' * m'))))
        with ((m + e' * m') * sigma * (beta * L / (1 + e') - 2 * L / (m + e' * m'))) by now field.
      replace (L + L / (m + e' * m') + (L / (m + e' * m') + (beta * L / (1 + e') - 2 * L / (m + e' * m'))))
        with (L + beta * L / (1 + e')) by now field.
      replace ((m + e' * m') * sigma * (beta * L / (1 + e') - 2 * L / (m + e' * m')))
        with ((m + e' * m') * sigma * beta * L / (1 + e') - 2 * sigma * L) by now field.
      rewrite HBb2.
      now field.
    + (* C9: m*M0 + m'*M1 = L *)
      unfold S1. unfold M1. unfold S0. unfold M0.
      field_simplify.
      all: (now tauto || now field).
    + (* C13: beta = (M0 + (M0 + S0 + I) + (M1 + (M1 + S1 + I'))) / L *)
      subst I I'.
      unfold S1. unfold M1. unfold S0. unfold M0.
      now field.
Qed.
