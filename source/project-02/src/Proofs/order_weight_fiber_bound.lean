import Proofs.order_weight_cocycle_props

noncomputable section

open Filter Topology Metric Set Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.Order

private def order_weight_function (Q : ℂ[X]) (N : ℂ → ℝ) (m : ℕ) (T : Finset ℂ) (t : ℂ) : ℝ :=
  N t ^ 2 * ‖Q.eval t‖ ^ (m + 1) / ∏ β ∈ T, ‖t - β‖

private lemma order_weight_upper_bound {Q : ℂ[X]} {N : ℂ → ℝ} {m k : ℕ} {C : ℝ} (T : Finset ℂ)
    (h_eventually_le_log : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k) (t : ℂ) :
    order_weight_function Q N m T t ≤ ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖ := by
  unfold order_weight_function
  have hP : 0 ≤ ∏ β ∈ T, ‖t - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_cases h_matrix_eq_3 : Q.eval t = 0
  · simp [h_matrix_eq_3]
  · refine div_le_div_of_nonneg_right ?_ hP
    calc N t ^ 2 * ‖Q.eval t‖ ^ (m + 1) = ‖Q.eval t‖ * (‖Q.eval t‖ ^ m * N t ^ 2) := by ring
      _ ≤ ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (h_eventually_le_log t h_matrix_eq_3) (norm_nonneg _)

private lemma order_weight_tendsto_zero (Q : ℂ[X]) (C : ℝ) (k : ℕ) (T : Finset ℂ)
    (hT : Q.natDegree + 2 * k < T.card) :
    Tendsto (fun t => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖) (cocompact ℂ) (𝓝 0) := by
  set d := Q.natDegree
  set a := ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖
  set R := 1 + 2 * ∑ β ∈ T, ‖β‖
  set K := a * |C| * 2 ^ k * 2 ^ T.card
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := by
    have : 0 ≤ ∑ β ∈ T, ‖β‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have h_vanishing_graded : ∀ᶠ t in cocompact ℂ, R ≤ ‖t‖ := tendsto_norm_cocompact_atTop.eventually_ge_atTop R
  refine squeeze_zero_norm' (a := fun t => K / ‖t‖) ?_ (tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop)
  filter_upwards [h_vanishing_graded] with t ht
  have h1 : 1 ≤ ‖t‖ := hR.trans ht
  have height_of_finite_family_nonneg : 0 < ‖t‖ := zero_lt_one.trans_le h1
  have hQ : ‖Q.eval t‖ ≤ a * ‖t‖ ^ d := by
    rw [eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (d + 1), Q.coeff i * t ^ i‖
        ≤ ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i * t ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖ * ‖t‖ ^ i := by simp [norm_pow]
      _ ≤ ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i‖ * ‖t‖ ^ d :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = a * ‖t‖ ^ d := by rw [Finset.sum_mul]
  have hk : (1 + ‖t‖ ^ 2) ^ k ≤ 2 ^ k * ‖t‖ ^ (2 * k) := by
    have : 1 + ‖t‖ ^ 2 ≤ 2 * ‖t‖ ^ 2 := by nlinarith
    calc (1 + ‖t‖ ^ 2) ^ k ≤ (2 * ‖t‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) this k
      _ = 2 ^ k * ‖t‖ ^ (2 * k) := by rw [mul_pow, pow_mul]
  have hP : (‖t‖ / 2) ^ T.card ≤ ∏ β ∈ T, ‖t - β‖ := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β hβ => ?_
    have beta_norm_bound : 2 * ‖β‖ ≤ R - 1 := by
      have := Finset.single_le_sum (f := fun β : ℂ => ‖β‖) (fun _ _ => norm_nonneg _) hβ
      simp only [R]
      linarith
    have := norm_sub_norm_le t β
    linarith
  have hq_inv : 0 < (‖t‖ / 2) ^ T.card := by positivity
  have H_product_rule : 0 ≤ ∏ β ∈ T, ‖t - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hnorm : ‖‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖‖
      = ‖Q.eval t‖ * (|C| * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖ := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_norm, abs_of_nonneg H_product_rule,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖t‖ ^ 2) ^ k)]
  rw [hnorm]
  calc ‖Q.eval t‖ * (|C| * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖
      ≤ (a * ‖t‖ ^ d) * (|C| * (2 ^ k * ‖t‖ ^ (2 * k))) / (‖t‖ / 2) ^ T.card :=
        div_le_div₀ (by positivity)
          (mul_le_mul hQ (mul_le_mul_of_nonneg_left hk (abs_nonneg C)) (by positivity) (by positivity))
          hq_inv hP
    _ ≤ K / ‖t‖ := by
        rw [div_le_div_iff₀ hq_inv height_of_finite_family_nonneg]
        calc a * ‖t‖ ^ d * (|C| * (2 ^ k * ‖t‖ ^ (2 * k))) * ‖t‖
            = (a * |C| * 2 ^ k) * ‖t‖ ^ (d + 2 * k + 1) := by ring
          _ ≤ (a * |C| * 2 ^ k) * ‖t‖ ^ T.card :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hT) (by positivity)
          _ = K * (‖t‖ / 2) ^ T.card := by
            rw [div_pow]
            field_simp
            ring

private lemma order_weight_continuous {Q : ℂ[X]} {N : ℂ → ℝ} {m k : ℕ} {C : ℝ} {T : Finset ℂ}
    (hcont : ContinuousOn N {t | Q.eval t ≠ 0}) (house_nonneg_house_function_and_theta_polynomials : ∀ t, Q.eval t ≠ 0 → 0 ≤ N t)
    (h_eventually_le_log : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k)
    (hT : ∀ β ∈ T, Q.eval β ≠ 0 ∧ ∃ M, ∀ᶠ w in 𝓝 β, N w ≤ M * ‖w - β‖) :
    Continuous (order_weight_function Q N m T) := by
  classical
  have one_minus_eps_commutes_with_ad : Continuous fun t => Q.eval t := Q.continuous
  have H_product_rule : ∀ S : Finset ℂ, Continuous fun t : ℂ => ∏ β ∈ S, ‖t - β‖ := fun S =>
    continuous_finsetProd _ fun β _ => (continuous_id.sub continuous_const).norm
  have hF0 : ∀ t, 0 ≤ order_weight_function Q N m T t := fun t => by
    unfold order_weight_function
    exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  by_cases prod_monic : Q.eval t₀ = 0
  ·
    have ht₀ : t₀ ∉ T := fun h => (hT t₀ h).1 prod_monic
    have hP : ∏ β ∈ T, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => ht₀ (h ▸ hβ))
    have complex_sign_to_zmod2 : order_weight_function Q N m T t₀ = 0 := by simp [order_weight_function, prod_monic]
    have hB : Tendsto (fun t => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) / ∏ β ∈ T, ‖t - β‖) (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun t : ℂ => ‖Q.eval t‖ * (C * (1 + ‖t‖ ^ 2) ^ k) := by fun_prop
      have := hc.continuousAt.div (H_product_rule T).continuousAt hP
      simpa [Pi.div_def, prod_monic] using this.tendsto
    rw [ContinuousAt, complex_sign_to_zmod2]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB hF0
      (order_weight_upper_bound T h_eventually_le_log)
  by_cases hT₀ : t₀ ∈ T
  ·
    obtain ⟨-, M, hM⟩ := hT t₀ hT₀
    have complex_sign_to_zmod2 : order_weight_function Q N m T t₀ = 0 := by
      simp [order_weight_function, Finset.prod_eq_zero (f := fun β => ‖t₀ - β‖) hT₀ (by simp)]
    have hP : ∏ β ∈ T.erase t₀, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hβ) h.symm)
    have hD : Tendsto (fun w => M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T.erase t₀, ‖w - β‖)
        (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun w : ℂ => M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) := by fun_prop
      have := hc.continuousAt.div (H_product_rule _).continuousAt hP
      simpa [Pi.div_def] using this.tendsto
    have kernel_nonzero : ∀ᶠ w in 𝓝 t₀, Q.eval w ≠ 0 := one_minus_eps_commutes_with_ad.continuousAt.eventually_ne prod_monic
    have hle : ∀ᶠ w in 𝓝 t₀, order_weight_function Q N m T w ≤
        M ^ 2 * ‖w - t₀‖ * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T.erase t₀, ‖w - β‖ := by
      filter_upwards [hM, kernel_nonzero] with w hw hw'
      have hN := house_nonneg_house_function_and_theta_polynomials w hw'
      have hsq : N w ^ 2 ≤ (M * ‖w - t₀‖) ^ 2 := pow_le_pow_left₀ hN hw 2
      unfold order_weight_function
      rw [← Finset.mul_prod_erase T (fun β => ‖w - β‖) hT₀]
      rcases eq_or_ne w t₀ with rfl | hw₀
      · simp
      have ha : 0 < ‖w - t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw₀)
      have hP' : 0 ≤ ∏ β ∈ T.erase t₀, ‖w - β‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      rw [← div_div]
      refine div_le_div_of_nonneg_right ?_ hP'
      rw [div_le_iff₀ ha]
      have hq : 0 ≤ ‖Q.eval w‖ ^ (m + 1) := pow_nonneg (norm_nonneg _) _
      nlinarith [mul_le_mul_of_nonneg_right hsq hq]
    rw [ContinuousAt, complex_sign_to_zmod2]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall hF0) hle
  ·
    have hP : ∏ β ∈ T, ‖t₀ - β‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun β hβ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hT₀ (h ▸ hβ))
    have hN : ContinuousAt N t₀ :=
      hcont.continuousAt ((isOpen_ne_fun one_minus_eps_commutes_with_ad continuous_const).mem_nhds prod_monic)
    exact ((hN.pow 2).mul (one_minus_eps_commutes_with_ad.continuousAt.norm.pow (m + 1))).div (H_product_rule T).continuousAt hP

theorem fiber_card_bound_and_zero_set_decomposition_statement : zero_set_finiteness := by
  intro Q N m k C _ hcont hlocal ⟨t₁, h_t1_mem, h_cont_cond⟩
  by_contra hinf
  obtain ⟨T, sub_mem_span, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Q.natDegree + 2 * k + 1)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ β ∈ T, Q.eval β ≠ 0 ∧ N β = 0 := fun β hβ => sub_mem_span (Finset.mem_coe.2 hβ)
  have house_nonneg_house_function_and_theta_polynomials : ∀ t, Q.eval t ≠ 0 → 0 ≤ N t := fun t ht => by
    obtain ⟨h, -, hh, -⟩ := (hlocal t ht).2.1
    exact hh ▸ norm_nonneg _
  have hT : ∀ β ∈ T, Q.eval β ≠ 0 ∧ ∃ M, ∀ᶠ w in 𝓝 β, N w ≤ M * ‖w - β‖ := fun β hβ =>
    ⟨(house_zero_eq_zero_house_function_and_theta_polynomials β hβ).1, (hlocal β (house_zero_eq_zero_house_function_and_theta_polynomials β hβ).1).2.2 (house_zero_eq_zero_house_function_and_theta_polynomials β hβ).2⟩
  have h_eventually_le_log : ∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k :=
    fun t ht => (hlocal t ht).1
  set F := order_weight_function Q N m T with hF
  have hFc : Continuous F := order_weight_continuous hcont house_nonneg_house_function_and_theta_polynomials h_eventually_le_log hT
  have hF0 : ∀ t, 0 ≤ F t := fun t => by
    simp only [hF, order_weight_function]
    positivity
  have h_obtain_4 : ∀ t, 0 < F t → Q.eval t ≠ 0 ∧ t ∉ T := by
    intro t ht
    refine ⟨fun h0 => ?_, fun htT => ?_⟩
    · simp [hF, order_weight_function, h0] at ht
    · simp [hF, order_weight_function, (house_zero_eq_zero_house_function_and_theta_polynomials t htT).2] at ht
  have prod_pos_2 : ∀ t ∉ T, 0 < ∏ β ∈ T, ‖t - β‖ := fun t ht =>
    Finset.prod_pos fun β hβ => norm_pos_iff.2 (sub_ne_zero.2 fun h => ht (h ▸ hβ))
  have h_pos_8 : 0 < F t₁ := by
    have h_t1_not_in_t : t₁ ∉ T := fun h => h_cont_cond (house_zero_eq_zero_house_function_and_theta_polynomials t₁ h).2
    simp only [hF, order_weight_function]
    exact div_pos (mul_pos (pow_pos (lt_of_le_of_ne (house_nonneg_house_function_and_theta_polynomials t₁ h_t1_mem) (Ne.symm h_cont_cond)) 2)
      (pow_pos (norm_pos_iff.2 h_t1_mem) _)) (prod_pos_2 t₁ h_t1_not_in_t)
  have h_tendsto_zero_3 : Tendsto F (cocompact ℂ) (𝓝 0) :=
    squeeze_zero hF0 (order_weight_upper_bound T h_eventually_le_log)
      (order_weight_tendsto_zero Q C k T (by omega))
  obtain ⟨s, hs⟩ := hFc.exists_forall_ge' t₁
    ((h_tendsto_zero_3.eventually (gt_mem_nhds h_pos_8)).mono fun _ h => h.le)
  have hFs : 0 < F s := h_pos_8.trans_le (hs t₁)
  set P : ℂ[X] := ∏ β ∈ T, (X - Polynomial.C β) with hP
  have eval_product_eq : ∀ w, ‖P.eval w‖ = ∏ β ∈ T, ‖w - β‖ := fun w => by
    simp [hP, eval_prod, norm_prod]
  have hopen : IsOpen {t | F t = F s} := by
    refine isOpen_iff_mem_nhds.2 fun t (ht : F t = F s) => ?_
    obtain ⟨h_matrix_eq_3, htT⟩ := h_obtain_4 t (ht ▸ hFs)
    have h_bound_56 : P.eval t ≠ 0 := norm_ne_zero_iff.1 ((eval_product_eq t).symm ▸ (prod_pos_2 t htT).ne')
    obtain ⟨h, han, hh, hle⟩ := (hlocal t h_matrix_eq_3).2.1
    set G : ℂ → ℂ := fun w => h w ^ 2 * Q.eval w ^ (m + 1) / P.eval w with hG
    have h_norm_g_eq : ∀ w, ‖G w‖ = ‖h w‖ ^ 2 * ‖Q.eval w‖ ^ (m + 1) / ∏ β ∈ T, ‖w - β‖ := fun w => by
      simp only [hG, norm_div, norm_mul, norm_pow, eval_product_eq]
    have hd : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ G w := by
      filter_upwards [han.eventually_analyticAt, P.continuous.continuousAt.eventually_ne h_bound_56]
        with w hw sup_tangent_det_pos
      exact ((hw.differentiableAt.pow 2).mul (Q.differentiableAt.pow _)).div P.differentiableAt sup_tangent_det_pos
    have h_aeval_ne_zero_3 : ‖G t‖ = F s := by
      rw [h_norm_g_eq, hh, ← ht]
      rfl
    have h_dim_bound_10 : ∀ᶠ w in 𝓝 t, ‖G w‖ ≤ F w := by
      filter_upwards [hle] with w hw
      rw [h_norm_g_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hmax : IsLocalMax (norm ∘ G) t := by
      filter_upwards [h_dim_bound_10] with w hw
      exact hw.trans ((hs w).trans h_aeval_ne_zero_3.ge)
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hmax, h_dim_bound_10] with w hw h_bound_67
    exact le_antisymm (hs w) (by rw [← h_aeval_ne_zero_3, ← hw]; exact h_bound_67)
  have huniv : {t | F t = F s} = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hFc continuous_const, hopen⟩ ⟨s, rfl⟩
  obtain ⟨β, hβ⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  have h_f_eq : F β = F s := by
    have : β ∈ {t | F t = F s} := huniv ▸ mem_univ β
    exact this
  have beta_ne_zero : F β = 0 := by
    simp [hF, order_weight_function, (house_zero_eq_zero_house_function_and_theta_polynomials β hβ).2]
  exact hFs.ne' (h_f_eq ▸ beta_ne_zero)

end bounded_height_framework.height_bound_conjectures_2.Order
