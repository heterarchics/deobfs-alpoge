import Proofs.viscosity_solution_equiv
import Proofs.mv_poly_growth_and_diff
import Proofs.root_separation_bounds_2
import Proofs.mv_poly_analyticity
import Proofs.norm_smoothness_bounds
import Proofs.implicit_function_local

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation

open smooth_approximation_tools_2.implicit_function_roots_2

variable {n : ℕ}

private theorem diophantine_approximation_inequality_main_multivariable_approximation {y δ N M K : ℝ} {a k L e c : ℕ} (hδ : 0 < δ)
    (hN : 2 ≤ N) (h_delta_bound_7 : δ ≤ N ^ e) (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K) (hKc : K ^ 2 ≤ 2 ^ c)
    (ha : 2 * k + 2 * L + e + c + 1 ≤ a) (h : y ^ 2 < (δ / N ^ a) ^ a) : y * (K * M ^ L) < δ ^ k := by
  have hN1 : 1 ≤ N := by linarith
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have delta_pow_ne_zero : δ ^ a ≤ δ ^ (2 * k) * N ^ (e * a) := by
    have hsplit : δ ^ a = δ ^ (2 * k) * δ ^ (a - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ (a - 2 * k) ≤ (N ^ e) ^ (a - 2 * k) := pow_le_pow_left₀ hδ.le h_delta_bound_7 _
      _ = N ^ (e * (a - 2 * k)) := by rw [pow_mul]
      _ ≤ N ^ (e * a) := pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have exp_nilpotent_intertiner : e * a + (c + 2 * L) ≤ a * a := by nlinarith
  have hKM : (K * M ^ L) ^ 2 ≤ N ^ (c + 2 * L) := by
    rw [mul_pow, ← pow_mul, pow_add]
    refine mul_le_mul (hKc.trans (pow_le_pow_left₀ (by norm_num) hN c)) ?_ (by positivity) (by positivity)
    calc M ^ (L * 2) ≤ N ^ (L * 2) := pow_le_pow_left₀ (by linarith) hMN _
      _ = N ^ (2 * L) := by rw [mul_comm]
  have km_pow_l_sq_pos : 0 < (K * M ^ L) ^ 2 := by positivity
  have sieve_nonzero_cond : (δ / N ^ a) ^ a = δ ^ a / N ^ (a * a) := by rw [div_pow, ← pow_mul]
  have hsq : (y * (K * M ^ L)) ^ 2 < (δ ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc y ^ 2 * (K * M ^ L) ^ 2 < δ ^ a / N ^ (a * a) * (K * M ^ L) ^ 2 := by
          rw [← sieve_nonzero_cond]; exact mul_lt_mul_of_pos_right h km_pow_l_sq_pos
      _ ≤ δ ^ a / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ ≤ δ ^ (2 * k) * N ^ (e * a) / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ = δ ^ (2 * k) * (N ^ (e * a + (c + 2 * L)) / N ^ (a * a)) := by rw [pow_add]; ring
      _ ≤ δ ^ (2 * k) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hN1 exp_nilpotent_intertiner
      _ = δ ^ (2 * k) := mul_one _
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def normalized_polynomial_evaluation_main_multivariable_approximation (K : ℝ) (L : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (ξ : complex_vector_main_multivariable_approximation n) : ℝ :=
  ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ / (K * (1 + ‖ξ‖) ^ L)

private def root_separation_bound_main_multivariable_approximation (K : ℝ) (L : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) : Prop :=
  ∀ (ξ : complex_vector_main_multivariable_approximation n) (t t' : ℂ), MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 → ring_hom_from_pq Z.eqn (ξ, t) = 0 →
    ring_hom_from_pq Z.eqn (ξ, t') = 0 → t ≠ t' → ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖

open Classical in
private def choose_close_root (K : ℝ) (L : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (q : complex_vector_main_multivariable_approximation (n + 1)) : ℂ :=
  if h : ∃ t, ring_hom_from_pq Z.eqn (Fin.tail q, t) = 0 ∧ ‖q 0 - t‖ < normalized_polynomial_evaluation_main_multivariable_approximation K L Z (Fin.tail q) / 2 then
    h.choose else 0

private def root_approximation_map (κ : ℝ) (A : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (q : complex_vector_main_multivariable_approximation (n + 1)) : complex_vector_main_multivariable_approximation (n + 1) := fun j =>
  (κ : ℂ) * ring_hom_from_pq Z.eqn (Fin.tail q, q 0) * Function.update q 0 1 j ^ A /
    MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds ^ Z.eqn.natDegree

private theorem root_uniqueness_in_disk {K : ℝ} {L : ℕ} {Z : implicit_function_data_main_multivariable_approximation n} (hK : 0 < K) (hsep : root_separation_bound_main_multivariable_approximation K L Z)
    {ξ : complex_vector_main_multivariable_approximation n} {t t' : ℂ} (hΔ : MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0) (ht : ring_hom_from_pq Z.eqn (ξ, t) = 0)
    (ht' : ring_hom_from_pq Z.eqn (ξ, t') = 0) (hlt : ‖t - t'‖ < normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ) : t = t' := by
  by_contra kernel_nonzero
  have h1 := hsep ξ t t' hΔ ht ht' kernel_nonzero
  have hpos : 0 < K * (1 + ‖ξ‖) ^ L := by positivity
  rw [normalized_polynomial_evaluation_main_multivariable_approximation, lt_div_iff₀ hpos] at hlt
  nlinarith

private theorem root_convergence_bound {K : ℝ} {L : ℕ} {Z : implicit_function_data_main_multivariable_approximation n} (hK : 0 < K) (hsep : root_separation_bound_main_multivariable_approximation K L Z)
    {q : complex_vector_main_multivariable_approximation (n + 1)} {t : ℂ} (hΔ : MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0)
    (ht : ring_hom_from_pq Z.eqn (Fin.tail q, t) = 0) (hq : ‖q 0 - t‖ < normalized_polynomial_evaluation_main_multivariable_approximation K L Z (Fin.tail q) / 2) :
    choose_close_root K L Z q = t := by
  unfold choose_close_root
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    refine root_uniqueness_in_disk hK hsep hΔ h1 ht ?_
    calc ‖hex.choose - t‖ = ‖(q 0 - t) - (q 0 - hex.choose)‖ := by congr 1; ring
      _ ≤ ‖q 0 - t‖ + ‖q 0 - hex.choose‖ := norm_sub_le _ _
      _ < _ := by linarith
  · exact absurd ⟨t, ht, hq⟩ hex

private theorem root_approximation_analytic (κ : ℝ) (A : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) {q : complex_vector_main_multivariable_approximation (n + 1)}
    (hq : MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0) : AnalyticAt ℂ (root_approximation_map κ A Z) q := by
  rw [analyticAt_pi_iff]
  intro j
  have hw : AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation (n + 1) => Function.update q 0 1 j) q := by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact analyticAt_const
    · simp only [Function.update_of_ne hj]
      exact (ContinuousLinearMap.proj j : complex_vector_main_multivariable_approximation (n + 1) →L[ℂ] ℂ).analyticAt q
  exact ((analyticAt_const.mul (polynomial_analyticity_split.composed_split_analytic Z.eqn q)).mul (hw.pow A)).div
    ((polynomial_analyticity_split.eval_tail_analytic Z.discriminant_bound_polynomial_coefficient_height_bounds q).pow _) (pow_ne_zero _ hq)

private theorem norm_inequality_bound_main_multivariable_approximation {κ : ℝ} {A : ℕ} {Z : implicit_function_data_main_multivariable_approximation n} (hκ : 0 < κ) {q : complex_vector_main_multivariable_approximation (n + 1)}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0) (hq : squared_norm_sum_main_multivariable_approximation (root_approximation_map κ A Z q) < 1) :
    κ * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A <
      2 ^ A * ‖MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ Z.eqn.natDegree := by
  set w := Function.update q 0 1 with h_w_def_2
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) Finset.univ_nonempty
  have hw0 : ‖w 0‖ = 1 := by simp [w]
  have htail : ‖Fin.tail q‖ ≤ ‖w j‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : Fin.tail q i = w i.succ := by
      simp [w, Fin.tail]
    rw [hi]; exact hj _ (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ ‖w j‖ := hw0 ▸ hj 0 (Finset.mem_univ _)
  have hM : 1 + ‖Fin.tail q‖ ≤ 2 * ‖w j‖ := by linarith
  have h_scaled_product_cont : ‖root_approximation_map κ A Z q j‖ < 1 := by
    have hle : ‖root_approximation_map κ A Z q j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (root_approximation_map κ A Z q) :=
      Finset.single_le_sum (f := fun i => ‖root_approximation_map κ A Z q i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (root_approximation_map κ A Z q j)]
  have complex_sign_to_zmod2 : ‖root_approximation_map κ A Z q j‖ = κ * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A /
      ‖MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ Z.eqn.natDegree := by
    simp [root_approximation_map, w, norm_pow, abs_of_pos hκ]
  rw [complex_sign_to_zmod2, div_lt_one (by positivity)] at h_scaled_product_cont
  calc κ * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A
      ≤ κ * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ * (2 * ‖w j‖) ^ A := by gcongr
    _ = 2 ^ A * (κ * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A) := by ring
    _ < _ := mul_lt_mul_of_pos_left h_scaled_product_cont (by positivity)


private theorem root_existence_near_approximation {K w_lower_bound : ℝ} {L l_degree : ℕ} {Z : implicit_function_data_main_multivariable_approximation n} (hK : 0 < K) (h_nonneg_10 : 0 ≤ w_lower_bound)
    (poly_eval_bound : ∀ ξ : complex_vector_main_multivariable_approximation n, ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ w_lower_bound * (1 + ‖ξ‖) ^ l_degree) {ξ : complex_vector_main_multivariable_approximation n} {s : ℂ}
    (hΔ : MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0)
    (hq : ((4 * K) ^ Z.eqn.natDegree + w_lower_bound ^ Z.eqn.natDegree) * ‖ring_hom_from_pq Z.eqn (ξ, s)‖ *
      (1 + ‖ξ‖) ^ ((L + l_degree) * Z.eqn.natDegree) < ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ Z.eqn.natDegree) :
    ∃ t, ring_hom_from_pq Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < 1 ∧ ‖s - t‖ < normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ / 4 := by
  set d := Z.eqn.natDegree
  set M := 1 + ‖ξ‖ with matrix_def_proof
  set δ := ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖
  set y := ‖ring_hom_from_pq Z.eqn (ξ, s)‖
  have hM1 : 1 ≤ M := by simp [M]
  have m_pos_x : 0 < M := by linarith
  have hδ : 0 < δ := norm_pos_iff.2 hΔ
  have hy : 0 ≤ y := norm_nonneg _
  have c_pos : 0 < w_lower_bound := by
    rcases h_nonneg_10.lt_or_eq with h | h
    · exact h
    · have := poly_eval_bound ξ; rw [← h, zero_mul] at this; linarith
  have h_in_z_a : M ^ (l_degree * d) ≤ M ^ ((L + l_degree) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have ps_val_galois : M ^ (L * d) ≤ M ^ ((L + l_degree) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have house_one_le_one_house_function_and_theta_polynomials : y < 1 := by
    have h_delta_pow_le_bound : δ ^ d ≤ w_lower_bound ^ d * M ^ ((L + l_degree) * d) := by
      calc δ ^ d ≤ (w_lower_bound * M ^ l_degree) ^ d := pow_le_pow_left₀ hδ.le (poly_eval_bound ξ) d
        _ = w_lower_bound ^ d * M ^ (l_degree * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr
    have hlt : w_lower_bound ^ d * M ^ ((L + l_degree) * d) * y < w_lower_bound ^ d * M ^ ((L + l_degree) * d) * 1 := by
      have : w_lower_bound ^ d * y * M ^ ((L + l_degree) * d) ≤ ((4 * K) ^ d + w_lower_bound ^ d) * y * M ^ ((L + l_degree) * d) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have h_inverse_diff_sum : normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ / 4 = δ / (4 * K * M ^ L) := by
    rw [normalized_polynomial_evaluation_main_multivariable_approximation, ← matrix_def_proof, div_div]; congr 1; ring
  have y_lt_bound : y < (normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ / 4) ^ d := by
    rw [h_inverse_diff_sum, div_pow, lt_div_iff₀ (by positivity)]
    have : y * (4 * K * M ^ L) ^ d ≤ ((4 * K) ^ d + w_lower_bound ^ d) * y * M ^ ((L + l_degree) * d) := by
      rw [mul_pow, ← pow_mul]
      calc y * ((4 * K) ^ d * M ^ (L * d)) ≤ y * ((4 * K) ^ d * M ^ ((L + l_degree) * d)) := by gcongr
        _ = (4 * K) ^ d * y * M ^ ((L + l_degree) * d) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith
  have diff_sum_pos : 0 < normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ / 4 := by rw [h_inverse_diff_sum]; positivity
  set ρ := min 1 (normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ / 4)
  have hρ : 0 < ρ := lt_min one_pos diff_sum_pos
  have norm_yt_bound : y < ρ ^ d := by
    rcases min_choice 1 (normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ / 4) with h | h
    · rw [show ρ = 1 from h, one_pow]; exact house_one_le_one_house_function_and_theta_polynomials
    · rw [show ρ = normalized_polynomial_evaluation_main_multivariable_approximation K L Z ξ / 4 from h]; exact y_lt_bound
  obtain ⟨t, ht, hst⟩ := mapped_polynomial_roots.root_existence_near_approximate Z ξ s hρ norm_yt_bound
  exact ⟨t, ht, hst.trans_le (min_le_left _ _), hst.trans_le (min_le_right _ _)⟩

private theorem root_map_differentiable {K : ℝ} {L : ℕ} {Z : implicit_function_data_main_multivariable_approximation n} (hK : 0 < K)
    (hsep : root_separation_bound_main_multivariable_approximation K L Z) {q : complex_vector_main_multivariable_approximation (n + 1)} {t : ℂ}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0) (ht : ring_hom_from_pq Z.eqn (Fin.tail q, t) = 0)
    (hq : ‖q 0 - t‖ < normalized_polynomial_evaluation_main_multivariable_approximation K L Z (Fin.tail q) / 4) : DifferentiableAt ℂ (choose_close_root K L Z) q := by
  obtain ⟨c, hc0, hc⟩ := polynomial_analyticity_split.has_deriv_at_nonzero_under_vanishing Z hΔ ht
  obtain ⟨φ, hφt, h_phi_6, h_witness_76⟩ :=
    implicit_function.implicit_function_theorem_implicit_function (polynomial_analyticity_split.cont_diff_at_one_of_multivariate_poly Z.eqn _) hc hc0 ht
  let T : complex_vector_main_multivariable_approximation (n + 1) →L[ℂ] complex_vector_main_multivariable_approximation n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hT : ∀ q', T q' = Fin.tail q' := fun q' => rfl
  have hgd : DifferentiableAt ℂ (fun q' => φ (T q')) q := h_phi_6.comp q T.differentiableAt
  have h_eventually_in_poly : ∀ᶠ q' in 𝓝 q, ring_hom_from_pq Z.eqn (Fin.tail q', φ (T q')) = 0 :=
    (T.continuous.tendsto q).eventually h_witness_76
  have eval_continuous_x : Continuous fun q' : complex_vector_main_multivariable_approximation (n + 1) => MvPolynomial.eval (T q') Z.discriminant_bound_polynomial_coefficient_height_bounds :=
    (MvPolynomial.continuous_eval Z.discriminant_bound_polynomial_coefficient_height_bounds).comp T.continuous
  have h_eventually_in_u : ∀ᶠ q' in 𝓝 q, MvPolynomial.eval (T q') Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 :=
    eval_continuous_x.continuousAt.eventually_ne hΔ
  have continuous_diff_sum : Continuous fun q' : complex_vector_main_multivariable_approximation (n + 1) => normalized_polynomial_evaluation_main_multivariable_approximation K L Z (T q') / 2 := by
    unfold normalized_polynomial_evaluation_main_multivariable_approximation
    refine ((eval_continuous_x.norm.div ?_ fun q' => ?_).div_const 2)
    · exact continuous_const.mul ((continuous_const.add T.continuous.norm).pow L)
    · positivity
  have h_continuous_at_4 : ContinuousAt (fun q' : complex_vector_main_multivariable_approximation (n + 1) => ‖q' 0 - φ (T q')‖) q :=
    ((continuous_apply 0).continuousAt.sub hgd.continuousAt).norm
  have pos_diff_sum : 0 < normalized_polynomial_evaluation_main_multivariable_approximation K L Z (Fin.tail q) := by
    unfold normalized_polynomial_evaluation_main_multivariable_approximation; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  have h_eventually_close : ∀ᶠ q' in 𝓝 q, ‖q' 0 - φ (T q')‖ < normalized_polynomial_evaluation_main_multivariable_approximation K L Z (T q') / 2 := by
    refine h_continuous_at_4.eventually_lt continuous_diff_sum.continuousAt ?_
    show ‖q 0 - φ (Fin.tail q)‖ < normalized_polynomial_evaluation_main_multivariable_approximation K L Z (Fin.tail q) / 2
    rw [hφt]; linarith
  have heq : choose_close_root K L Z =ᶠ[𝓝 q] fun q' => φ (T q') := by
    filter_upwards [h_eventually_in_poly, h_eventually_in_u, h_eventually_close] with q' h1 h2 h3
    exact root_convergence_bound hK hsep h2 h1 h3
  exact hgd.congr_of_eventuallyEq heq


theorem prop_implication_i_holds_main_multivariable_approximation : implicit_function_roots_2 := by
  intro hL n Z
  obtain ⟨K1, L1, hK1, hsep⟩ := mapped_polynomial_roots.root_separation_bound_mapped_polynomial_roots Z
  obtain ⟨K2, L2, hK2, box_extension_bound⟩ := mapped_polynomial_roots.root_separation_lipschitz_bound Z
  obtain ⟨w_lower_bound, l_degree, h_nonneg_10, poly_eval_bound⟩ := smooth_approximation_tools_2.liouville_polynomial_growth.mv_polynomial_growth_differentiability.mv_poly_polynomial_growth Z.discriminant_bound_polynomial_coefficient_height_bounds
  set d := Z.eqn.natDegree with hd
  set A := (L1 + l_degree) * d with hA
  set κ : ℝ := 2 ^ A * ((4 * K1) ^ d + w_lower_bound ^ d) with kappa_def
  have hκ : 0 < κ := by positivity
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt w_lower_bound (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt ((2 * K1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3⟩ := pow_unbounded_of_one_lt (((n + 1 : ℝ) * κ * K2) ^ 2) (by norm_num : (1 : ℝ) < 2)
  have v_le_bound_expr : ∀ q : complex_vector_main_multivariable_approximation (n + 1), MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 →
      squared_norm_sum_main_multivariable_approximation (root_approximation_map κ A Z q) < 1 → ((4 * K1) ^ d + w_lower_bound ^ d) * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ *
        (1 + ‖Fin.tail q‖) ^ ((L1 + l_degree) * d) < ‖MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ d := by
    intro q h1 h2
    have h := norm_inequality_bound_main_multivariable_approximation hκ h1 h2
    have h_pow_pos_3 : (0 : ℝ) < 2 ^ A := by positivity
    refine lt_of_mul_lt_mul_left ?_ h_pow_pos_3.le
    calc 2 ^ A * (((4 * K1) ^ d + w_lower_bound ^ d) * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A)
        = κ * ‖ring_hom_from_pq Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A := by rw [kappa_def]; ring
      _ < _ := h
  have pos_diff_sum : ∀ ξ : complex_vector_main_multivariable_approximation n, MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 → 0 < normalized_polynomial_evaluation_main_multivariable_approximation K1 L1 Z ξ := fun ξ hΔ => by
    unfold normalized_polynomial_evaluation_main_multivariable_approximation; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  refine ⟨{q | MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 ∧ squared_norm_sum_main_multivariable_approximation (root_approximation_map κ A Z q) < 1}, choose_close_root K1 L1 Z,
    2 * (d + 1) + 2 * (L1 + (L2 + A)) + (c0 + l_degree) + c1 + matrix_divisibility_implies_subspace_preservation + 1, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous fun q : complex_vector_main_multivariable_approximation (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply i.succ
    exact norm_smoothness_derivatives.analytic_set_nonvanishing_lt_one (g := fun q => MvPolynomial.eval (Fin.tail q) Z.discriminant_bound_polynomial_coefficient_height_bounds)
      hL ((MvPolynomial.continuous_eval Z.discriminant_bound_polynomial_coefficient_height_bounds).comp hT)
      (fun q _ => polynomial_analyticity_split.eval_tail_analytic Z.discriminant_bound_polynomial_coefficient_height_bounds q) (fun q hq => root_approximation_analytic κ A Z hq)
  · intro q hq
    obtain ⟨t, ht, -, hlt⟩ := root_existence_near_approximation hK1 h_nonneg_10 poly_eval_bound hq.1 (v_le_bound_expr q hq.1 hq.2)
    exact (root_map_differentiable hK1 hsep hq.1 ht hlt).differentiableWithinAt
  · intro q hq
    obtain ⟨t, ht, h1, hlt⟩ := root_existence_near_approximation hK1 h_nonneg_10 poly_eval_bound hq.1 (v_le_bound_expr q hq.1 hq.2)
    have hσ := pos_diff_sum _ hq.1
    rw [root_convergence_bound hK1 hsep hq.1 ht (by linarith)]
    exact ⟨⟨ht, hq.1⟩, h1.le⟩
  · rintro ⟨ξ, t⟩ ⟨ht, hΔ⟩ s hs
    simp only [implicit_function_data_main_multivariable_approximation.distance_p1X_2L] at ht hΔ hs ⊢
    set M := 1 + ‖ξ‖ with matrix_def_proof
    set δ := ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ with h_det_eq_9
    have hδ : 0 < δ := norm_pos_iff.2 hΔ
    have hM1 : 1 ≤ M := by simp [M]
    have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ := Finset.sum_nonneg fun i _ => by positivity
    have hN : 2 ≤ 2 + squared_norm_sum_main_multivariable_approximation ξ := by linarith
    have hMN : M ≤ 2 + squared_norm_sum_main_multivariable_approximation ξ := by
      have hξ : ‖ξ‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have hi : ‖ξ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        nlinarith [norm_nonneg (ξ i)]
      simp only [M]; linarith
    have h_delta_bound_7 : δ ≤ (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ (c0 + l_degree) := by
      calc δ ≤ w_lower_bound * M ^ l_degree := poly_eval_bound ξ
        _ ≤ 2 ^ c0 * (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ l_degree := by gcongr
        _ ≤ (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ c0 * (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ l_degree := by gcongr
        _ = (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ (c0 + l_degree) := (pow_add _ _ _).symm
    have hi := diophantine_approximation_inequality_main_multivariable_approximation (k := 1) (L := L1) (c := c1) (K := 2 * K1) hδ hN
      h_delta_bound_7 hM1 hMN (by positivity) hc1.le (by omega) hs
    have hii := diophantine_approximation_inequality_main_multivariable_approximation (k := 0) (L := 0) (c := 0) (K := 1) hδ hN
      h_delta_bound_7 hM1 hMN one_pos (by norm_num) (by omega) hs
    have multivariable_approx := diophantine_approximation_inequality_main_multivariable_approximation (k := d) (L := L2 + A) (c := matrix_divisibility_implies_subspace_preservation) (K := (n + 1 : ℝ) * κ * K2)
      hδ hN h_delta_bound_7 hM1 hMN (by positivity) hc3.le (by omega) hs
    simp only [pow_zero, mul_one, pow_one] at hi hii
    have half_r_s_eq : ‖s - t‖ < normalized_polynomial_evaluation_main_multivariable_approximation K1 L1 Z ξ / 2 := by
      have : normalized_polynomial_evaluation_main_multivariable_approximation K1 L1 Z ξ / 2 = δ / (2 * K1 * M ^ L1) := by
        rw [normalized_polynomial_evaluation_main_multivariable_approximation, ← matrix_def_proof, div_div]; congr 1; ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have hP : ‖ring_hom_from_pq Z.eqn (ξ, s)‖ ≤ K2 * M ^ L2 * ‖s - t‖ := box_extension_bound ξ t s ht hii.le
    have hw : ∀ j, ‖Function.update (Fin.cons s ξ : complex_vector_main_multivariable_approximation (n + 1)) 0 1 j‖ ≤ M := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [M]
      · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
        exact (norm_le_pi_norm ξ i).trans (by simp [M])
    set X := κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A / δ ^ d with h_ratio_quantity_eq
    have h_log_height_nonneg_3 : 0 ≤ X := by positivity
    have h_n_plus_one_x_lt_one : (n + 1 : ℝ) * X < 1 := by
      rw [h_ratio_quantity_eq, mul_div_assoc', div_lt_one (by positivity)]
      calc (n + 1 : ℝ) * (κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A)
          = ‖s - t‖ * ((n + 1 : ℝ) * κ * K2 * M ^ (L2 + A)) := by rw [pow_add]; ring
        _ < δ ^ d := multivariable_approx
    have hX1 : X ≤ 1 := by nlinarith
    have h_scaled_product_cont : ∀ j, ‖root_approximation_map κ A Z (Fin.cons s ξ) j‖ ≤ X := by
      intro j
      have complex_sign_to_zmod2 : ‖root_approximation_map κ A Z (Fin.cons s ξ) j‖ = κ * ‖ring_hom_from_pq Z.eqn (ξ, s)‖ *
          ‖Function.update (Fin.cons s ξ : complex_vector_main_multivariable_approximation (n + 1)) 0 1 j‖ ^ A / δ ^ d := by
        simp only [root_approximation_map, Fin.tail_cons, Fin.cons_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hκ, δ, ← hd]
      rw [complex_sign_to_zmod2, h_ratio_quantity_eq]
      gcongr
      exact hw j
    refine ⟨⟨by simpa using hΔ, ?_⟩, root_convergence_bound hK1 hsep (by simpa using hΔ) (by simpa using ht)
      (by simpa using half_r_s_eq)⟩
    calc squared_norm_sum_main_multivariable_approximation (root_approximation_map κ A Z (Fin.cons s ξ)) ≤ ∑ _j : Fin (n + 1), X ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h_scaled_product_cont j) 2
      _ = (n + 1 : ℝ) * X ^ 2 := by simp
      _ ≤ (n + 1 : ℝ) * X := by gcongr; nlinarith
      _ < 1 := h_n_plus_one_x_lt_one

end bounded_height_framework.main_multivariable_approximation
