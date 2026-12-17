import Proofs.integral_operator_ode

noncomputable section

open Set Metric

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.ode_fixed_point_lipschitz

open integral_operator_and_ode_map

variable {N R : ℕ}

private theorem eval_norm_le_sup_norm (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (t : Icc (0 : ℝ) 1) :
    ‖(fun m => x m t : complex_vector_main_multivariable_approximation N)‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m =>
    (ContinuousMap.norm_coe_le_norm (x m) t).trans (norm_le_pi_norm x m)

private theorem mv_poly_bounded_lipschitz (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ z ∈ closedBall (0 : complex_vector_main_multivariable_approximation N) r, ∀ z' ∈ closedBall (0 : complex_vector_main_multivariable_approximation N) r, ∀ i l,
      ‖MvPolynomial.eval z (F i l)‖ ≤ M ∧
        ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖ := by
  set Φ : complex_vector_main_multivariable_approximation N → Fin R → Fin N → ℂ := fun z i l => MvPolynomial.eval z (F i l) with hΦ
  have hd : ContDiff ℂ 1 Φ :=
    contDiff_pi.2 fun i => contDiff_pi.2 fun l => (AnalyticOnNhd.eval_mvPolynomial (F i l)).contDiff
  have hK : IsCompact (closedBall (0 : complex_vector_main_multivariable_approximation N) r) := isCompact_closedBall 0 r
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨L, hL⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  refine ⟨max M 0, L, le_max_right _ _, L.2, fun z hz z' hz' i l => ⟨?_, ?_⟩⟩
  · calc ‖MvPolynomial.eval z (F i l)‖ = ‖Φ z i l‖ := rfl
      _ ≤ ‖Φ z‖ := (norm_le_pi_norm (Φ z i) l).trans (norm_le_pi_norm (Φ z) i)
      _ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
  · calc ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ = ‖(Φ z - Φ z') i l‖ := rfl
      _ ≤ ‖Φ z - Φ z'‖ := (norm_le_pi_norm ((Φ z - Φ z') i) l).trans (norm_le_pi_norm (Φ z - Φ z') i)
      _ = dist (Φ z) (Φ z') := (dist_eq_norm _ _).symm
      _ ≤ L * dist z z' := hL.dist_le_mul z hz z' hz'
      _ = L * ‖z - z'‖ := by rw [dist_eq_norm]

private theorem aeval_sum_eval_eq (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R)
    (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (l : Fin N) (t : Icc (0 : ℝ) 1) :
    (∑ i, c i • MvPolynomial.aeval x (F i l)) t = eval_polynomial_family F (fun m => x m t) c l := by
  simp [ContinuousMap.sum_apply, mvpolynomial_aeval_first_component, eval_polynomial_family]

private theorem eval_linear_combination_bound (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R) (z : complex_vector_main_multivariable_approximation N)
    (M : ℝ) (hM : ∀ i l, ‖MvPolynomial.eval z (F i l)‖ ≤ M) (l : Fin N) :
    ‖eval_polynomial_family F z c l‖ ≤ R * ‖c‖ * M := by
  unfold eval_polynomial_family
  calc ‖∑ i, c i * MvPolynomial.eval z (F i l)‖ ≤ ∑ i : Fin R, ‖c‖ * M :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm c i) (hM i l) (norm_nonneg _) (norm_nonneg _))
    _ = R * ‖c‖ * M := by simp [mul_assoc]

private theorem eval_linear_combination_lipschitz (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R) (z z' : complex_vector_main_multivariable_approximation N)
    (L : ℝ) (hL : ∀ i l, ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖)
    (l : Fin N) : ‖eval_polynomial_family F z c l - eval_polynomial_family F z' c l‖ ≤ R * ‖c‖ * L * ‖z - z'‖ := by
  unfold eval_polynomial_family
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, (c i * MvPolynomial.eval z (F i l) - c i * MvPolynomial.eval z' (F i l))‖
        ≤ ∑ i : Fin R, ‖c‖ * (L * ‖z - z'‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (norm_le_pi_norm c i) (hL i l) (norm_nonneg _) (norm_nonneg _))
    _ = R * ‖c‖ * L * ‖z - z'‖ := by simp [mul_assoc]

private theorem flow_map_bound (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r M : ℝ)
    (hM : ∀ z ∈ closedBall (0 : complex_vector_main_multivariable_approximation N) r, ∀ i l, ‖MvPolynomial.eval z (F i l)‖ ≤ M) (omega1_relation : 0 ≤ M)
    (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R) (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (hx : ‖x‖ ≤ r) :
    ‖integral_ode_map F (y, c) x‖ ≤ ‖y‖ + R * ‖c‖ * M := by
  have h0 : 0 ≤ ‖y‖ + R * ‖c‖ * M := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun l => ?_
  have h1 : ‖ContinuousMap.const (Icc (0 : ℝ) 1) (y l)‖ ≤ ‖y‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by simpa using norm_le_pi_norm y l
  have h2 : ‖∑ i, c i • MvPolynomial.aeval x (F i l)‖ ≤ R * ‖c‖ * M := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    rw [aeval_sum_eval_eq]
    exact eval_linear_combination_bound F c _ M (hM _ (mem_closedBall_zero_iff.2 ((eval_norm_le_sup_norm x t).trans hx))) l
  calc ‖integral_ode_map F (y, c) x l‖
        = ‖ContinuousMap.const (Icc (0 : ℝ) 1) (y l) + integral_operator (∑ i, c i • MvPolynomial.aeval x (F i l))‖ := rfl
    _ ≤ ‖y‖ + R * ‖c‖ * M := (norm_add_le _ _).trans (add_le_add h1 ((integral_operator_norm_le_one _).trans h2))

private theorem flow_map_lipschitz (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r L : ℝ) (l_pos : 0 ≤ L)
    (hL : ∀ z ∈ closedBall (0 : complex_vector_main_multivariable_approximation N) r, ∀ z' ∈ closedBall (0 : complex_vector_main_multivariable_approximation N) r, ∀ i l,
      ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖)
    (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R) (x x' : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (hx : ‖x‖ ≤ r) (hx' : ‖x'‖ ≤ r) :
    ‖integral_ode_map F (y, c) x - integral_ode_map F (y, c) x'‖ ≤ R * ‖c‖ * L * ‖x - x'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have he : (integral_ode_map F (y, c) x - integral_ode_map F (y, c) x') l =
      integral_operator ((∑ i, c i • MvPolynomial.aeval x (F i l)) - ∑ i, c i • MvPolynomial.aeval x' (F i l)) := by
    simp only [Pi.sub_apply, integral_ode_map, map_sub]
    abel
  rw [he]
  refine (integral_operator_norm_le_one _).trans ((ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_)
  rw [ContinuousMap.sub_apply, aeval_sum_eval_eq, aeval_sum_eval_eq]
  refine (eval_linear_combination_lipschitz F c _ _ L
    (hL _ (mem_closedBall_zero_iff.2 ((eval_norm_le_sup_norm x t).trans hx))
      _ (mem_closedBall_zero_iff.2 ((eval_norm_le_sup_norm x' t).trans hx'))) l).trans ?_
  have : ‖(fun m => x m t : complex_vector_main_multivariable_approximation N) - fun m => x' m t‖ ≤ ‖x - x'‖ := by
    have existence_special_eigenvector : ((fun m => x m t : complex_vector_main_multivariable_approximation N) - fun m => x' m t) = fun m => (x - x') m t := by
      funext m; simp
    rw [existence_special_eigenvector]; exact eval_norm_le_sup_norm (x - x') t
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem fixed_point_existence_and_uniqueness (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T : ℝ) (hT : 0 < T) :
    ∃ ρ > 0, ∃ X : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)), ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R),
      ‖y‖ < T → ‖c‖ < ρ →
      integral_operator_and_ode_map.integral_ode_map F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → integral_operator_and_ode_map.integral_ode_map F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (integral_operator_and_ode_map.integral_ode_map F (y, c)) (Metric.ball 0 (T + 1)) := by
  obtain ⟨M, L, omega1_relation, l_pos, hML⟩ := mv_poly_bounded_lipschitz F (T + 1)
  set ρ : ℝ := 1 / (2 * (R * (M + L) + 1)) with hρ
  have hD : 0 < R * (M + L) + 1 := by positivity
  have h_delta_bound_7 : 0 < ρ := by positivity
  have h_j_bound_4 : ∀ c : complex_vector_main_multivariable_approximation R, ‖c‖ < ρ → R * ‖c‖ * M ≤ 1 / 2 ∧ R * ‖c‖ * L ≤ 1 / 2 := by
    intro c hc
    have hc' : (R * (M + L) + 1) * ‖c‖ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hc.le hD.le
      rw [hρ] at this
      calc (R * (M + L) + 1) * ‖c‖ ≤ (R * (M + L) + 1) * (1 / (2 * (R * (M + L) + 1))) := this
        _ = 1 / 2 := by field_simp
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hn := norm_nonneg c
    constructor <;> nlinarith [mul_nonneg hR omega1_relation, mul_nonneg hR l_pos, mul_nonneg (mul_nonneg hR l_pos) hn,
      mul_nonneg (mul_nonneg hR omega1_relation) hn]
  have key : ∀ p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R, ∃ x : Fin N → C(Icc (0 : ℝ) 1, ℂ), ‖p.1‖ < T → ‖p.2‖ < ρ →
      integral_ode_map F p x = x ∧ ‖x‖ ≤ T + 1 := by
    rintro ⟨y, c⟩
    by_cases hp : ‖y‖ < T ∧ ‖c‖ < ρ
    · obtain ⟨hM', hL'⟩ := h_j_bound_4 c hp.2
      set s : Set (Fin N → C(Icc (0 : ℝ) 1, ℂ)) := closedBall 0 (T + 1)
      have hmaps : MapsTo (integral_ode_map F (y, c)) s s := fun x hx => by
        rw [mem_closedBall_zero_iff] at hx ⊢
        linarith [flow_map_bound F (T + 1) M (fun z hz i l => (hML z hz z hz i l).1) omega1_relation y c x hx]
      have hcon : ContractingWith (1 / 2) (hmaps.restrict (integral_ode_map F (y, c)) s s) := by
        refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul ?_⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        rw [mem_closedBall_zero_iff] at ha hb
        have := flow_map_lipschitz F (T + 1) L l_pos (fun z hz z' hz' i l => (hML z hz z' hz' i l).2) y c a b ha hb
        simp only [MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        calc ‖integral_ode_map F (y, c) a - integral_ode_map F (y, c) b‖ ≤ R * ‖c‖ * L * ‖a - b‖ := this
          _ ≤ 1 / 2 * ‖a - b‖ := mul_le_mul_of_nonneg_right hL' (norm_nonneg _)
      obtain ⟨x, hxs, hfix, -⟩ := hcon.exists_fixedPoint' (isClosed_closedBall.isComplete) hmaps
        (mem_closedBall_self (by linarith) : (0 : Fin N → C(Icc (0 : ℝ) 1, ℂ)) ∈ s) (edist_ne_top _ _)
      exact ⟨x, fun _ _ => ⟨hfix, mem_closedBall_zero_iff.1 hxs⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose X hX using key
  refine ⟨ρ, h_delta_bound_7, X, fun y c hy hc => ?_⟩
  obtain ⟨hfix, h_witness_94⟩ := hX (y, c) hy hc
  obtain ⟨hM', hL'⟩ := h_j_bound_4 c hc
  have hlip : ∀ a b : Fin N → C(Icc (0 : ℝ) 1, ℂ), ‖a‖ ≤ T + 1 → ‖b‖ ≤ T + 1 →
      ‖integral_ode_map F (y, c) a - integral_ode_map F (y, c) b‖ ≤ 1 / 2 * ‖a - b‖ := fun a b ha hb =>
    (flow_map_lipschitz F (T + 1) L l_pos (fun z hz z' hz' i l => (hML z hz z' hz' i l).2) y c a b ha hb).trans
      (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
  refine ⟨hfix, ?_, fun x hx h_stabilizer_2 => ?_, ?_⟩
  · rw [← hfix]
    linarith [flow_map_bound F (T + 1) M (fun z hz i l => (hML z hz z hz i l).1) omega1_relation y c (X (y, c)) h_witness_94]
  · have h := hlip x (X (y, c)) hx h_witness_94
    rw [h_stabilizer_2, hfix] at h
    have : ‖x - X (y, c)‖ = 0 := by linarith [norm_nonneg (x - X (y, c))]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm]
    rw [mem_ball_zero_iff] at ha hb
    simpa using hlip a b ha.le hb.le

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.ode_fixed_point_lipschitz
