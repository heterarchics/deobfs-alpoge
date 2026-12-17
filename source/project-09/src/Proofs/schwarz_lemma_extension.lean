import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.schwarz_lemma_extension

private lemma norm_sq_smul_norm_sq_properties_and_scaling {N : ℕ} (c : ℂ) (V : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • V) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation V := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma inner_product_scalar_mul {N : ℕ} (y V : complex_vector_main_multivariable_approximation N) (c : ℂ) :
    normalized_schur_complement y (c • V) = ‖c‖ ^ 2 * normalized_schur_complement y V := by
  unfold normalized_schur_complement
  rw [norm_sq_smul_norm_sq_properties_and_scaling, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma norm_pos_on_sphere {N : ℕ} {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa using Function.ne_iff.mp hy
  unfold squared_norm_sum_main_multivariable_approximation
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuous_on_bilinear_form {N : ℕ} {A : Set ℂ} {y V : ℂ → complex_vector_main_multivariable_approximation N} (hy : ContinuousOn y A)
    (hV : ContinuousOn V A) (h0 : ∀ z ∈ A, y z ≠ 0) :
    ContinuousOn (fun z => normalized_schur_complement (y z) (V z)) A := by
  have hn : ∀ {W : ℂ → complex_vector_main_multivariable_approximation N}, ContinuousOn W A → ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (W z)) A := by
    intro W hW
    unfold squared_norm_sum_main_multivariable_approximation
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hW).norm.pow 2
  have hd : ContinuousOn (fun z => star (y z) ⬝ᵥ V z) A := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn hy).star).mul ((continuous_apply i).comp_continuousOn hV)
  unfold normalized_schur_complement
  refine ContinuousOn.div (((hn hy).mul (hn hV)).sub (hd.norm.pow 2)) ((hn hy).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (norm_pos_on_sphere (h0 z hz)).ne'

theorem schwarz_lemma_type_extension {N : ℕ} {S : Set (complex_vector_main_multivariable_approximation N)} (hS : 0 ∉ S) {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hX : DifferentiableOn ℂ X (ball 0 1)) (h_step_cond : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {M : ℝ} (hM : 0 < M)
    (h_det_norm_lower_bound : 64 * M ^ 2 ≤ normalized_schur_complement (X 0) (deriv X 0)) :
    ∃ g : ℂ → complex_vector_main_multivariable_approximation N, DifferentiableOn ℂ g (ball 0 M) ∧ (∀ z ∈ ball (0 : ℂ) M, g z ∈ S) ∧
      normalized_schur_complement (g 0) (deriv g 0) = 1 ∧ ∀ z ∈ ball (0 : ℂ) M, normalized_schur_complement (g z) (deriv g z) ≤ 16 := by
  classical
  obtain ⟨Y, h_y_def_3⟩ : ∃ Y : ℂ → complex_vector_main_multivariable_approximation N, Y = fun z => X (z / 2) := ⟨_, rfl⟩
  have half_r_s_eq : ∀ z ∈ ball (0 : ℂ) 2, z / 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_div] at hz ⊢
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have norm_imag_bound : ∀ z ∈ ball (0 : ℂ) 2, Y z ∈ S := fun z hz => by rw [h_y_def_3]; exact h_step_cond _ (half_r_s_eq z hz)
  have log_height_nonneg_2 : ∀ z ∈ ball (0 : ℂ) 2, Y z ≠ 0 := fun z hz h => hS (h ▸ norm_imag_bound z hz)
  have h_diff_at_5 : ∀ z ∈ ball (0 : ℂ) 2, HasDerivAt Y ((1 / 2 : ℂ) • deriv X (z / 2)) z := by
    intro z hz
    have h1 : HasDerivAt X (deriv X (z / 2)) (z / 2) :=
      (hX.differentiableAt (isOpen_ball.mem_nhds (half_r_s_eq z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℂ)
    rw [h_y_def_3]
    exact h1.scomp z h2
  have diff_on_ball : DifferentiableOn ℂ Y (ball 0 2) := fun z hz =>
    (h_diff_at_5 z hz).differentiableAt.differentiableWithinAt
  have h_deriv_diff : DifferentiableOn ℂ (deriv Y) (ball 0 2) := diff_on_ball.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  set k : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) ^ 2 * normalized_schur_complement (Y z) (deriv Y z) with k_def
  have hk : ContinuousOn k (closedBall 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuous_on_bilinear_form (diff_on_ball.continuousOn.mono hsub) (h_deriv_diff.continuousOn.mono hsub)
      fun z hz => log_height_nonneg_2 z (hsub hz)
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hk
  have transition_matrix_existence : k 0 = (1 / 4) * normalized_schur_complement (X 0) (deriv X 0) := by
    have h := (h_diff_at_5 0 (mem_ball_self (by norm_num))).deriv
    have h_base_eq : Y 0 = X 0 := by rw [h_y_def_3]; simp
    simp only [k_def]
    rw [h, inner_product_scalar_mul, h_base_eq, zero_div]
    norm_num
  set algebraic_structure_data_centralizer_adjoin_approximation := k z₀ with h_eval_eq_zero
  have h_approximation_bound : 16 * M ^ 2 ≤ algebraic_structure_data_centralizer_adjoin_approximation := by
    have : k 0 ≤ k z₀ := hmax (mem_closedBall_self zero_le_one)
    rw [transition_matrix_existence] at this
    nlinarith
  have h_pos_approx : 0 < algebraic_structure_data_centralizer_adjoin_approximation := by nlinarith
  have h_norm : ‖z₀‖ ≤ 1 := by simpa using hz₀
  have h_norm_lt_one : ‖z₀‖ < 1 := by
    rcases h_norm.lt_or_eq with h | h
    · exact h
    · exfalso
      have : algebraic_structure_data_centralizer_adjoin_approximation = 0 := by simp [h_eval_eq_zero, k_def, h]
      linarith
  set a : ℝ := 1 - ‖z₀‖ ^ 2 with ha
  have h_a_pos : 0 < a := by nlinarith [norm_nonneg z₀]
  have main_implication_one_holds_number_theoretic_transfer : a ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  set F₀ := normalized_schur_complement (Y z₀) (deriv Y z₀) with hF₀
  have h_centralizer_eq : algebraic_structure_data_centralizer_adjoin_approximation = a ^ 2 * F₀ := rfl
  set μ := Real.sqrt algebraic_structure_data_centralizer_adjoin_approximation with hμ
  have mu_pos : 0 < μ := Real.sqrt_pos.2 h_pos_approx
  have h_mu_sq : μ ^ 2 = algebraic_structure_data_centralizer_adjoin_approximation := Real.sq_sqrt h_pos_approx.le
  have h_four_m_le_mu : 4 * M ≤ μ := Real.le_sqrt_of_sq_le (by nlinarith)
  set ρ : ℝ := a / μ with hρ
  have rho_pos : 0 < ρ := div_pos h_a_pos mu_pos
  have rho_sq_eq : ρ ^ 2 * algebraic_structure_data_centralizer_adjoin_approximation = a ^ 2 := by
    rw [hρ, div_pow, h_mu_sq]; field_simp
  obtain ⟨g, g_def⟩ : ∃ g : ℂ → complex_vector_main_multivariable_approximation N, g = fun w => Y (z₀ + (ρ : ℂ) * w) := ⟨_, rfl⟩
  have existence_special_eigenvector : ∀ w ∈ ball (0 : ℂ) M, ‖z₀ + (ρ : ℂ) * w‖ < 1 ∧ a / 4 ≤ 1 - ‖z₀ + (ρ : ℂ) * w‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M := by simpa using hw
    have norm_rho_w_lt : ‖(ρ : ℂ) * w‖ < a / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
      have : ρ * ‖w‖ < ρ * (μ / 4) := mul_lt_mul_of_pos_left (by linarith) rho_pos
      calc ρ * ‖w‖ < ρ * (μ / 4) := this
        _ = a / 4 := by rw [hρ]; field_simp
    have distance_triangle_ineq := norm_add_le z₀ ((ρ : ℂ) * w)
    set t := ‖z₀ + (ρ : ℂ) * w‖
    have height_of_finite_family_nonneg : 0 ≤ t := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have hgmem : ∀ w ∈ ball (0 : ℂ) M, z₀ + (ρ : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    intro w hw
    have := (existence_special_eigenvector w hw).1
    simp only [mem_ball, dist_zero_right]
    linarith
  have hgd : ∀ w ∈ ball (0 : ℂ) M, HasDerivAt g ((ρ : ℂ) • deriv Y (z₀ + (ρ : ℂ) * w)) w := by
    intro w hw
    have h1 : HasDerivAt Y (deriv Y (z₀ + (ρ : ℂ) * w)) (z₀ + (ρ : ℂ) * w) :=
      (diff_on_ball.differentiableAt (isOpen_ball.mem_nhds (hgmem w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => z₀ + (ρ : ℂ) * w) (ρ : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (ρ : ℂ)).const_add z₀
    rw [g_def]
    exact h1.scomp w h2
  have schur_complement_nonneg : ∀ w ∈ ball (0 : ℂ) M,
      normalized_schur_complement (g w) (deriv g w) = ρ ^ 2 * normalized_schur_complement (Y (z₀ + (ρ : ℂ) * w)) (deriv Y (z₀ + (ρ : ℂ) * w)) := by
    intro w hw
    rw [(hgd w hw).deriv, inner_product_scalar_mul, Complex.norm_real, Real.norm_of_nonneg rho_pos.le, g_def]
  have zero_in_ball_2 : (0 : ℂ) ∈ ball (0 : ℂ) M := mem_ball_self hM
  refine ⟨g, fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => by rw [g_def]; exact norm_imag_bound _ (hgmem w hw), ?_, ?_⟩
  · rw [schur_complement_nonneg 0 zero_in_ball_2]
    simp only [mul_zero, add_zero]
    rw [← hF₀]
    have h3 : ρ ^ 2 * F₀ * algebraic_structure_data_centralizer_adjoin_approximation = 1 * algebraic_structure_data_centralizer_adjoin_approximation := by
      calc ρ ^ 2 * F₀ * algebraic_structure_data_centralizer_adjoin_approximation = (ρ ^ 2 * algebraic_structure_data_centralizer_adjoin_approximation) * F₀ := by ring
        _ = a ^ 2 * F₀ := by rw [rho_sq_eq]
        _ = 1 * algebraic_structure_data_centralizer_adjoin_approximation := by rw [h_centralizer_eq, one_mul]
    exact mul_right_cancel₀ h_pos_approx.ne' h3
  · intro w hw
    rw [schur_complement_nonneg w hw]
    obtain ⟨coordinate_satisfies_H, hza⟩ := existence_special_eigenvector w hw
    set z := z₀ + (ρ : ℂ) * w
    set F := normalized_schur_complement (Y z) (deriv Y z)
    have h_k_lt_z : (1 - ‖z‖ ^ 2) ^ 2 * F ≤ algebraic_structure_data_centralizer_adjoin_approximation := hmax (by simpa using coordinate_satisfies_H.le)
    have hb : a ^ 2 / 16 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      have h4 : 0 ≤ a / 4 := by positivity
      have := pow_le_pow_left₀ h4 hza 2
      linarith [show (a / 4) ^ 2 = a ^ 2 / 16 by ring]
    rcases le_or_gt F 0 with hF | hF
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hF]
    · have h1 : a ^ 2 * F ≤ 16 * algebraic_structure_data_centralizer_adjoin_approximation := by
        have := mul_le_mul_of_nonneg_right hb hF.le
        linarith
      have h2 : ρ ^ 2 * F * algebraic_structure_data_centralizer_adjoin_approximation ≤ 16 * algebraic_structure_data_centralizer_adjoin_approximation := by
        calc ρ ^ 2 * F * algebraic_structure_data_centralizer_adjoin_approximation = (ρ ^ 2 * algebraic_structure_data_centralizer_adjoin_approximation) * F := by ring
          _ = a ^ 2 * F := by rw [rho_sq_eq]
          _ ≤ 16 * algebraic_structure_data_centralizer_adjoin_approximation := h1
      exact le_of_mul_le_mul_right (by linarith) h_pos_approx

end bounded_height_framework.main_multivariable_approximation.schwarz_lemma_extension
