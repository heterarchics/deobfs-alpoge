module

public import Proofs.sieve_weight_construction
public import Proofs.large_sieve_bound_3
public import Proofs.module_extension_map
public import Proofs.shifted_pair_sum
public import Proofs.weighted_prime_exception_bound
public import Proofs.rat_integral_functional
public import Proofs.projection_contraction_props
public import Proofs.rational_approximation_bounds_8
public import Proofs.rational_approximation_sum_2
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_invariant_under_group_action_sieve_cone_convolution_main_constructions {w : main_construction_data_additive_combinatorics_sieve L} (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F) : norm_from_origin (g • y) = norm_from_origin y := by
  have h := smul_preserves_distance g y y
  rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at h
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

theorem product_bound_le_20S2M {c option_bool_fin_pair_type S X M : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (l_pos : 0 ≤ option_bool_fin_pair_type) (hL : option_bool_fin_pair_type ≤ 2 * S)
    (hX : X + 1 ≤ M) (hM : 0 ≤ M) : 10 * c * (X + 1) * option_bool_fin_pair_type ≤ 20 * S ^ 2 * M := by
  have h0 : 0 ≤ c * option_bool_fin_pair_type := mul_nonneg hc0 l_pos
  have h1 : c * option_bool_fin_pair_type ≤ S * (2 * S) := mul_le_mul hc hL l_pos (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h1 hM]

theorem log_expression_two_sided_bound {S : ℝ} (hS1 : 1 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ∧ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ≤ 320 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have main_implication : S / S⁻¹ ^ 14 = S ^ 15 := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [main_implication, Real.log_pow]
  have h0 := Real.log_nonneg hS1
  have h1 := Real.log_le_sub_one_of_pos hS0
  push_cast
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 hS0.le]

set_option maxHeartbeats 800000 in
theorem existence_of_rational_approximation_y_prime {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) (matrix_block_diagonal_support : partition_block) (hb_cast_k : norm_from_origin (matrix_block_diagonal_support.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_kernel_cond : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y' (fun P => spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step (w.A.res P) matrix_block_diagonal_support ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  obtain ⟨⟨hS, h_s_upper_bound, h_log_nonneg_57, hΛ⟩, hω, supported_by_k_3⟩ := hreg
  have h_support_ge_100_2 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have h_support_bound_5 : w.supported_by_K_only ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans supported_by_k_3
  have h_sqrt_bound_25 : (10 : ℝ) ^ 20 ≤ S := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_left₀ (by norm_num) h_support_ge_100_2 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := by linarith
  have rho_pos_3 : (0 : ℝ) ≤ ϱ := ϱ.2
  have wronskian_valuation_bounds_2 : 1 ≤ G := (one_le_pow₀ hS1).trans h_s_upper_bound
  have det_diophantine : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_one_le_pow_3 : 1 ≤ S ^ 7 := one_le_pow₀ hS1
  have h_ineq_20k : 20000 * S ^ 9 ≤ G := by
    have h1 : S ^ 50 = S ^ 9 * S ^ 41 := by ring
    have h2 : 20000 ≤ S ^ 41 := (by linarith : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have h3 : 0 ≤ S ^ 9 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have h_inv_bound : S ^ 7 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_pow_le_24 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have log_two_g_bound : Real.log (2 * G) ≤ 2 * S := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_log_nonneg_58 : 0 ≤ Real.log (2 * G) := Real.log_nonneg (by linarith)
  have htop : norm_from_origin (matrix_block_diagonal_support.top w.W) ≤ S := (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) hS0.le two_ne_zero).1 hb_cast_k
  have h_kernel_bound_2 : norm_from_origin (kernel_quotient_path_construction w.W (coordinate_projection_probabilistic_independence_bounds matrix_block_diagonal_support.I)) ≤ S := by
    rw [partition_block.top_eq_g_smul (W := w.W) matrix_block_diagonal_support, norm_invariant_under_group_action_sieve_cone_convolution_main_constructions] at htop
    exact htop
  have h_tag_negate_eq_2 : norm_from_origin (indexed_module_construction w.W matrix_block_diagonal_support.I) ≤ S := by
    rw [(antipodal_properties (pairing_holds (W := w.W) matrix_block_diagonal_support.I)).1]
    exact h_kernel_bound_2
  have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 ≤ S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have eta_in_interval : S⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have h_inv_pow_pos : 0 < S⁻¹ ^ 14 := by positivity
  have inv_pow_le_one_2 : S⁻¹ ^ 14 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_mul_inv_pow : S * S⁻¹ ^ 14 = S⁻¹ ^ 13 := by
    calc S * S⁻¹ ^ 14 = S⁻¹ ^ 13 * (S * S⁻¹) := by ring
      _ = S⁻¹ ^ 13 := by rw [hu, mul_one]
  have s_inv_pow_le_one : S⁻¹ ^ 13 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_eventually_2 : 1 / (2 * G) ≤ S⁻¹ ^ 13 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : S ^ 13 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have inv_four_u_le_inv_four : 4 * S⁻¹ ^ 13 ≤ S⁻¹ ^ 12 := by
    have : S⁻¹ ^ 13 = S⁻¹ ^ 12 * S⁻¹ := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left eta_in_interval (pow_nonneg hu0 12)
    linarith
  obtain ⟨h_poly_2, h_weights_transform⟩ := log_expression_two_sided_bound hS1
  have h_rho_bound : (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) ≤ 320 * S ^ 3 := by
    have := mul_le_mul h_kernel_cond h_weights_transform h_poly_2 hS0.le
    have e : S * (320 * S ^ 2) = 320 * S ^ 3 := by ring
    linarith
  have nonneg_product_6 : 0 ≤ (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) := mul_nonneg rho_pos_3 h_poly_2
  have d_pow_d_pos : w.supported_by_K_only * (S + 1) ≤ 2 * S ^ 2 := by
    have := mul_le_mul h_support_bound_5 (by linarith : S + 1 ≤ 2 * S) (by linarith) hS0.le
    have e : S * (2 * S) = 2 * S ^ 2 := by ring
    linarith
  have h_rho_bound_5 : (ϱ : ℝ) * (w.supported_by_K_only * (S + 1)) ≤ 2 * S ^ 3 := by
    have := mul_le_mul h_kernel_cond d_pow_d_pos (by positivity) hS0.le
    have e : S * (2 * S ^ 2) = 2 * S ^ 3 := by ring
    linarith
  have h_s_le_g : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_s_upper_bound
  have h_one_le_s3 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  have alg_dep_matroid_closure : 1000 * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 3)
    have e : S * S ^ 3 = S ^ 4 := by ring
    linarith
  obtain ⟨t0, h_rational_approx, -, h_rat_approx⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.rational_approximation_of_point w (kernel_quotient_valid (independent_family_measure.reindex_is_local matrix_block_diagonal_support.I)) hS1 h_inv_pow_pos inv_pow_le_one_2 h_kernel_bound_2
  obtain ⟨n0, h_approx_witness, -, rational_approx_bound⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.rational_approximation_finite_set w matrix_block_diagonal_support.I hS1 h_inv_pow_pos inv_pow_le_one_2 h_tag_negate_eq_2
  have ht := (main_construction_data_additive_combinatorics_sieve.IsRat.g w h_rational_approx matrix_block_diagonal_support.g).smul ϱ
  have hn := (main_construction_data_additive_combinatorics_sieve.IsRat.g w h_approx_witness matrix_block_diagonal_support.g).smul ϱ
  have h_support_bound_9 : w.supported_by_K_only ≤ 2 * G := by linarith
  have rank_exp_bound : (2 * G) ^ 10 ≤ ω.Λ := by
    have h1 : 2 * G ≤ G ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by linarith : (0 : ℝ) ≤ G)
      rw [pow_two]; exact this
    have h2 : (2 * G) ^ 10 ≤ (G ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    have h3 : (G ^ 2) ^ 10 ≤ G ^ 1000 := by rw [← pow_mul]; exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    linarith
  have lam_ge_hundred : (100 : ℝ) ≤ 2 * G := by linarith
  obtain ⟨v1, h_approximation_8, -, rational_approx_sum⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.rational_approximation_sum_existence w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) lam_ge_hundred h_support_bound_9 h_eventually_2 s_inv_pow_le_one
    (by linarith) (by linarith) (by linarith) (by linarith) rank_exp_bound hy ht
  have hX1 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 322 * S ^ 7 := by linarith
  have one_le_h := product_bound_le_20S2M spec_map_comp_eq h_support_bound_5 h_log_nonneg_58 log_two_g_bound hX1 (by positivity)
  have e1 : 20 * S ^ 2 * (322 * S ^ 7) = 6440 * S ^ 9 := by ring
  obtain ⟨v2, h_v2, -, h_sum_existence⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.rational_approximation_sum_existence w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) lam_ge_hundred h_support_bound_9 h_eventually_2 s_inv_pow_le_one
    (by linarith) (by linarith) (by linarith) (by linarith) rank_exp_bound h_approximation_8 hn
  have hX2 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + S⁻¹ ^ 13 +
      (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 643 * S ^ 7 := by linarith
  have h_coeff_vanishes_2 := product_bound_le_20S2M spec_map_comp_eq h_support_bound_5 h_log_nonneg_58 log_two_g_bound hX2 (by positivity)
  have e2 : 20 * S ^ 2 * (643 * S ^ 7) = 12860 * S ^ 9 := by ring
  refine ⟨v2, h_v2.mono ?_ ?_, ?_⟩
  · linarith
  · have t_pow_bound_2 : S ^ 30 = S ^ 9 * S ^ 21 := by ring
    have h21 : 20000 ≤ S ^ 21 := (by linarith     : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have := mul_le_mul_of_nonneg_left h21 (by     positivity : (0 : ℝ) ≤ S ^ 9)
    linarith
  · obtain ⟨g, hg0, independent_on_Z, hm⟩ := h
    refine ⟨g, hg0, independent_on_Z, ?_⟩
    have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity ω hm (prime_weight_structure.weight_exception_sum_bound.and_complexity ω rational_approx_sum h_sum_existence)
    refine prime_weight_structure.weight_exception_sum_bound.mono ω cubic_diophantine_bound_for_helper_fn (by have := pow_nonneg hu0 13; linarith) fun P hP hQ => ?_
    obtain ⟨h_log_height_nonneg_2, ⟨h_q_plus_one_bound, -⟩, ⟨card_lower_bound_5, -⟩⟩ := hQ
    have hPs : P ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 hP)
    have monic_root_height_bound : w.residual_map P (ϱ • (matrix_block_diagonal_support.g • t0)) = ϱ • (matrix_block_diagonal_support.g • w.residual_map P t0) := by
      rw [w.operator_homogeneity P ϱ, w.projection_is_module_homogeneous hPs matrix_block_diagonal_support.g t0]
    have hrn : w.residual_map P (ϱ • (matrix_block_diagonal_support.g • n0)) = ϱ • (matrix_block_diagonal_support.g • w.residual_map P n0) := by
      rw [w.operator_homogeneity P ϱ, w.projection_is_module_homogeneous hPs matrix_block_diagonal_support.g n0]
    have dt : dist (w.residual_map P (ϱ • (matrix_block_diagonal_support.g • t0))) (ϱ • matrix_block_diagonal_support.top (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [monic_root_height_bound, partition_block.top_eq_g_smul (W := w.A.res P) matrix_block_diagonal_support, normed_smul_metric_space.dist_smul_nnreal, _root_.dist_smul]
      have := mul_le_mul h_kernel_cond (show dist (w.residual_map P t0) (kernel_quotient_path_construction (w.A.res P) (coordinate_projection_probabilistic_independence_bounds matrix_block_diagonal_support.I)) ≤ S⁻¹ ^ 14 from h_rat_approx P hPs)
        dist_nonneg hS0.le
      linarith
    have eval_composed_with_w_nonzero : dist (w.residual_map P (ϱ • (matrix_block_diagonal_support.g • n0))) (ϱ • matrix_block_diagonal_support.tag_negate (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrn, partition_block.tag_negate, normed_smul_metric_space.dist_smul_nnreal, _root_.dist_smul]
      have := mul_le_mul h_kernel_cond (rational_approx_bound P hPs) dist_nonneg hS0.le
      linarith
    show dist (w.residual_map P v2) ((x P ⊞₂ ϱ • matrix_block_diagonal_support.top (w.A.res P)) ⊞₂ ϱ • matrix_block_diagonal_support.tag_negate (w.A.res P)) ≤ g P + (δ + S⁻¹ ^ 12)
    have e1 := dist_triangle (w.residual_map P v2) (w.residual_map P v1 ⊞₂ w.residual_map P (ϱ • (matrix_block_diagonal_support.g • n0)))
      ((x P ⊞₂ ϱ • matrix_block_diagonal_support.top (w.A.res P)) ⊞₂ ϱ • matrix_block_diagonal_support.tag_negate (w.A.res P))
    have e2 := op_lipschitz (w.residual_map P v1) (w.residual_map P (ϱ • (matrix_block_diagonal_support.g • n0))) (x P ⊞₂ ϱ • matrix_block_diagonal_support.top (w.A.res P))
      (ϱ • matrix_block_diagonal_support.tag_negate (w.A.res P))
    have eval_rename_sum_inr_eq_aeval_map := dist_triangle (w.residual_map P v1) (w.residual_map P y ⊞₂ w.residual_map P (ϱ • (matrix_block_diagonal_support.g • t0))) (x P ⊞₂ ϱ • matrix_block_diagonal_support.top (w.A.res P))
    have bounded_rational_projection_from_linear_map := op_lipschitz (w.residual_map P y) (w.residual_map P (ϱ • (matrix_block_diagonal_support.g • t0))) (x P) (ϱ • matrix_block_diagonal_support.top (w.A.res P))
    linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
