module

public import Proofs.foldl_distance_bound
public import Proofs.entropy_distance_bounds
public import Proofs.conditional_expectation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Dg : dense_data_structure W}

theorem orbit_point_near_fixed_point (good_points_density : zeta_measure_structure Dg) {n : ℕ} {σ Δ : Type} [Fintype σ] [DecidableEq σ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0} (h_kernel_cond : ∀ α, ∀ μ ∈ open_interval_one_to_p p, A α 0 μ ≤ ϱ)
    {S : ℝ} (hS : 100 ≤ S) (h_coe_to_nnreal_le : (ϱ : ℝ) ≤ S) {F f : product_finite_type → σ → ZMod (p ^ n)} (hF : uniform_random_variable F) {V : product_finite_type → Δ}
    (hV : Loc V) (hf : measurable_wrt f V) (nonvanishing_log_representation : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ S ^ 2)
    (hpr : probability_x (fun ω => F ω ≠ f ω) ≤ S ^ (-77 : ℝ)) :
    ∃ y₀ : W.M.F, stabilizer_of_coloring V y₀ ∧ dist (additive_combinatorics_sieve.Cone.cone_module_from_family good_points_density n A F) y₀ ≤ S ^ (-13 : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set J : ℝ := S ^ 25 with def_j_eq
  have j_squared_eq_neg_one : 0 < J := by positivity
  have left_kernel_of_one_minus_eps : 2 ≤ (⟨J, 0⟩ : Sc).J := by
    show (2 : ℝ) ≤ S ^ 25
    have : S ≤ S ^ 25 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hl : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ (⟨J, 0⟩ : Sc).J := by
    show _ ≤ S ^ 25
    exact nonvanishing_log_representation.trans (pow_le_pow_right₀ hS1 (by norm_num))
  have h_measure_bound_4 : approx_pair_shift_probabilistic_independence_bounds_2 0 (additive_combinatorics_sieve.Cone.cone_module_from_family good_points_density n A) fun E => ϱ • kernel_quotient_path_construction W E :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.phi_app_le_iff.1 (additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 good_points_density hA h_kernel_cond)
  have m_eq_seven : S ^ (-77 : ℝ) = (S ^ 77)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  have hτ : S ^ (-77 : ℝ) + S ^ (-77 : ℝ) ≤ (⟨J, 0⟩ : Sc).J⁻¹ ^ 3 := by
    show _ ≤ (S ^ 25)⁻¹ ^ 3
    rw [m_eq_seven, inv_pow, ← pow_mul]
    have h2 : (2 : ℝ) ≤ S ^ 2 := by nlinarith
    have hp : (0 : ℝ) < S ^ 75 := by positivity
    have e : (S ^ 77 : ℝ) = S ^ 75 * S ^ 2 := by rw [← pow_add]
    rw [e, ← two_mul, mul_inv, show (25 * 3 : ℕ) = 75 by norm_num]
    have : (S ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hi : 0 < (S ^ 75)⁻¹ := by positivity
    nlinarith
  have box_extension_bound := sieve_projection_bounds.close_to_local_projection_bound (s := ⟨J, 0⟩) left_kernel_of_one_minus_eps hl (additive_combinatorics_sieve.Cone.transform_preserves_validity good_points_density hA).eqv h_measure_bound_4 hF hV hf hpr hτ
  refine ⟨preserves_truncation V (additive_combinatorics_sieve.Cone.cone_module_from_family good_points_density n A F), sieve_projection_bounds.holds_for_shifted V _, box_extension_bound.trans ?_⟩
  have ha0 : (0 : ℝ) ≤ J⁻¹ ^ 3 := by positivity
  have imaginary_part_inequality : J⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have h_binomial_expansion := additive_combinatorics_sieve.binomial_entropy_power_bound ha0 imaginary_part_inequality
  have hr : (J⁻¹ ^ 3) ^ ((3 : ℝ) / 4) ≤ (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) imaginary_part_inequality (by norm_num)
  have h23 : (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) = J⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h_period_domain_exists : J⁻¹ ^ 3 * J = J⁻¹ ^ 2 := by
    field_simp
  have h_comp_cond : sieve_projection_bounds.f_i ⟨J, 0⟩ ≤ 2 * J⁻¹ := by
    unfold sieve_projection_bounds.f_i
    show √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * J) ≤ 2 * J⁻¹
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h13 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  rw [h13]
  have rho_pos_3 : (0 : ℝ) ≤ ϱ := ϱ.2
  have reduce_polynomial_identity_to_S : 2 * 0 + 4 * (ϱ : ℝ) * sieve_projection_bounds.f_i ⟨J, 0⟩ ≤ 8 * S * J⁻¹ := by
    have := mul_le_mul h_coe_to_nnreal_le h_comp_cond (sieve_projection_bounds.entropy_bound_nonneg _) hS0.le
    nlinarith
  refine reduce_polynomial_identity_to_S.trans ?_
  rw [def_j_eq, show (S ^ 25 : ℝ) = S ^ 13 * S ^ 12 by rw [← pow_add], mul_inv]
  have h12 : 8 * S ≤ S ^ 12 := by
    have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hi : 0 < (S ^ 13)⁻¹ := by positivity
  have ne_proof : 0 < S ^ 12 := by positivity
  calc 8 * S * ((S ^ 13)⁻¹ * (S ^ 12)⁻¹) = (S ^ 13)⁻¹ * (8 * S / S ^ 12) := by ring
    _ ≤ (S ^ 13)⁻¹ * 1 := by
        gcongr
        rw [div_le_one ne_proof]
        exact h12
    _ = (S ^ 13)⁻¹ := mul_one _

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing
