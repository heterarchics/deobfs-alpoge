module
public import Proofs.iterate_lift_matching
public import Proofs.lattice_distance_bound
public import Proofs.residual_geodesic_bound
public import Proofs.height_distance_bounds
public import Proofs.scaled_vertex_map_bounds
public import Proofs.lattice_approximation_bounds
public import Proofs.polynomial_degree_bounds
public import Proofs.height_displacement_bound
public import Proofs.lattice_pairing_reduction
public import Proofs.partition_existence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem height_scaling_ineq.height_scaling_inequality_lattice_approximation_and_height_bounds {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {Λ : chain_threshold_structure K} {ζ ζ' : martingale_type_via_monotone_linear_growth Λ M} (n : ℕ) (hn : 0 < n)
    (f : OnePoint K → OnePoint K)
    (pullback_pos_def_instance : ∀ s z, martingale_type_via_monotone_linear_growth.lipschitz_extension s ((n : ℝ≥0) • z) ζ' = (n : ℝ) * martingale_type_via_monotone_linear_growth.lipschitz_extension (f s) z ζ)
    {s s' : OnePoint K} (hs : f s = s') (z : M.F) (Lv : ℝ≥0) (m o : ℝ)
    (h : ((Lv / n : ℝ≥0) : ℝ) * m - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s' ((Lv / n) • z) ζ) :
    (Lv : ℝ) * m - n * o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (Lv • z) ζ' := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Lv • z = (n : ℝ≥0) • ((Lv / n) • z) := by rw [smul_smul, mul_div_cancel₀ _ hn']
  rw [hz, pullback_pos_def_instance, hs]
  have quadratic_form_real_part_nonnegativity : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((Lv / n : ℝ≥0) : ℝ) = Lv := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : (n : ℝ) * (((Lv / n : ℝ≥0) : ℝ) * m - o) = Lv * m - n * o := by
    rw [mul_sub, ← mul_assoc, hc]
  linarith

theorem height_scaling_ineq.log_linear_bound_power_decay_estimates {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) :
    Real.log (1 + h) ≤ T ^ 2 := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have h_lambda_shrink : 1 ≤ T ^ 62 := one_le_pow₀ analytic_approx
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 63 = T * T ^ 62 := by ring
    rw [this]; nlinarith
  have h2 : Real.log (1 + h) ≤ 63 * Real.log T := by
    have e : Real.log (T ^ 63) = 63 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith); linarith
  nlinarith

theorem height_scaling_ineq.sq_le_Z_implies_a_le_Z {a Z : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ Z) (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) : a ≤ Z := by
  nlinarith

theorem height_scaling_ineq.upper_bound_on_S {x combined_structural_conditions_analytic_coordinate_subalgebra valuation_bound_submodule upper_sub h_beta_2 β θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (jac_det_field : 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (valuation_bound_submodule_2 : 0 ≤ valuation_bound_submodule)
    (h_bound_56 : 0 ≤ upper_sub) (hN : valuation_bound_submodule ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (hU : upper_sub ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (beta_ne_zero : 0 < β) (inductive_bound : β ≤ h_beta_2) (hθ : 0 ≤ θ) :
    x ^ 2 * (valuation_bound_submodule + upper_sub) / 2 + 12 * (h_beta_2 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 + 20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_beta_2) +
        2 * ((combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8) / x ^ 2 ≤ 10 ^ 6 * combined_structural_conditions_analytic_coordinate_subalgebra ^ (10 ^ 6 : ℝ) * (θ + x) ^ ((1 : ℝ) / 8) := by
  have ha0 : 0 < h_beta_2 := by linarith
  have hxk : ∀ k : ℕ, k ≠ 0 → x ^ k ≤ x := fun k hk => pow_le_of_le_one hx0.le hx1 hk
  have h_last_result : combined_structural_conditions_analytic_coordinate_subalgebra ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 := le_self_pow₀ jac_det_field (by norm_num)
  have t1 : x ^ 2 * (valuation_bound_submodule + upper_sub) / 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x := by
    have h := mul_le_mul (hxk 2 (by norm_num)) (show valuation_bound_submodule + upper_sub ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra by linarith) (by linarith) hx0.le
    nlinarith
  have t2 : 12 * (h_beta_2 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 + 20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_beta_2) ≤
      12 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 4 + 240 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * β * x ^ 20 ≤ 20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * h_beta_2 * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left inductive_bound (by positivity : (0 : ℝ) ≤ 20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x ^ 20)
      linarith
    have e1 : (12 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 4 + 240 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x ^ 16) * ((x ^ 2) ^ 2 * h_beta_2) =
        12 * (h_beta_2 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8) + 12 * (20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * h_beta_2 * x ^ 20) := by ring
    rw [e1]
    linarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 2 * ((combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8) / x ^ 2 = 2 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 6 := by
    rw [div_eq_iff (by positivity)]
    ring
  have choice_2_aI1_n1_le_k0_2T : 12 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 4 ≤ 24 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x := by
    have := mul_le_mul (show combined_structural_conditions_analytic_coordinate_subalgebra + 1 ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 by linarith) (hxk 4 (by norm_num)) (by positivity) (by linarith)
    linarith
  have choice_a_n1_bound : 240 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x ^ 16 ≤ 240 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x := by
    have := mul_le_mul_of_nonneg_left (hxk 16 (by norm_num)) (by positivity : (0 : ℝ) ≤ 240 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3)
    linarith
  have card_le_two_pow_T : 2 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 6 ≤ 4 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x := by
    have := mul_le_mul (show combined_structural_conditions_analytic_coordinate_subalgebra + 1 ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 by linarith) (hxk 6 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hsum : x ^ 2 * (valuation_bound_submodule + upper_sub) / 2 + 12 * (h_beta_2 * (combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 + 20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_beta_2) +
      2 * ((combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8) / x ^ 2 ≤ 269 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x := by
    rw [bound_on_bind_one_pow_lie_lattice_entry_bounds]; linarith
  have c1 : x ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 : ℝ) / 8 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have c2 : x ^ ((1 : ℝ) / 8) ≤ (θ + x) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have matrix_divisibility_implies_subspace_preservation : combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ (10 ^ 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le jac_det_field (show (3 : ℝ) ≤ 10 ^ 6 by norm_num)
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have main_result_9 : 0 ≤ (θ + x) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have linear_bound_coefficient : 0 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 := by positivity
  have main_classification_result : 269 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 ≤ 10 ^ 6 * combined_structural_conditions_analytic_coordinate_subalgebra ^ (10 ^ 6 : ℝ) := by linarith
  have secondary_classification_result : 269 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * x ≤ 269 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * (θ + x) ^ ((1 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
  have combined_symplectic_specialization_result := mul_le_mul_of_nonneg_right main_classification_result main_result_9
  linarith

end spectral_character_approximation.lattice_approximation_and_height_bounds
