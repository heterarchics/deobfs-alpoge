import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace separation_implies_approximation_existence

theorem scaling_map_lipschitz_bound {A : masking_structure} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • x)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.filter_add_step q).g_lipschitz_and_bilinear_bound _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.filter_add_step q).sub_unit_trivial x y) (Nat.cast_nonneg m)

theorem dist_inverse_scaling_identity {A : masking_structure} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inverse_scaling_bound {A : masking_structure} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inverse_scaling_identity (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul from_membership he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem triangle_inequality_gsm {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.scaled_lambda 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.q_pow_ge_one_nat 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_fin_m_fintype.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) hK.card_fin_m_fintype.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have reduction_coordinate_height_dichotomy := hK.card_fin_m_fintype.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end separation_implies_approximation_existence

open separation_implies_approximation_existence in
theorem prop_m_holds_main_implication_chain_2 : prop_m_standard_approximation_step_bound_sieve_bilinear_intersection_axioms := by
  intro embedding_bounds_implies_sieve_2 height_submultiplicative_main prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist group_action_extension A n K hK σ _ _ _ Z z α γ a y hc
    h_weight_eq_2 hcard kernel_nonzero h_index_eq sieve_nonzero_cond y_exists hrp zero_set_degree_bound_degree_bounds_and_linear_dependence
  have hM := embedding_bounds_implies_sieve_2 K.S
  have height_bound_bilinear := (prop_e_bilinear K).1 σ
  have height_product_bound_height_invariance_and_dependence := (h_sieve_axioms K hK).2 Z z hc hcard
  have hL := prop_d_main_chain K hK Z (K.row_at_label σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_submult_bound, -, -⟩ := height_submultiplicative_main (F := A.F) 0 0
  have from_membership : 1 ≤ K.k := le_trans (hK.q_pow_ge_one_nat 122) hK.nodes.1
  have transfer_prop_a : 2 ≤ K.k := by
    have := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_k_le_d : (0 : ℝ) < K.k := by exact_mod_cast from_membership
  have he1 : 1 ≤ K.scaled_lambda 60 := hK.w_ge_one_bounded le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.normalized_squared_norm.1.le (hK.q_pow_ge_one 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have full_convolution_bound : K.S.compatible_family_truncated_gauge_approximation Z ((10 : ℕ) * K.π) := height_product_bound_height_invariance_and_dependence.1 h_weight_eq_2 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have n_negative : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_injective_23 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_factorial_bound : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_exp_bound_6 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.growth_rate_param := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_factorial_bound v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp K.growth_rate_param * Real.exp (z γ + K.growth_rate_param) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.growth_rate_param) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 sieve_nonzero_cond
  choose g hg using fun v => height_product_bound_height_invariance_and_dependence.2.1 α γ (N v) kernel_nonzero (h_exp_bound_6 v)
  obtain ⟨C, h_sum_sieve, last_component_5⟩ := group_action_extension K hK Z (K.row_at_label σ) (K.row_at_label σ) α γ a y N g
    (fun v => reindex_valuation (elementary_row_update α γ (N v))) hloc kernel_nonzero zero_set_degree_bound_degree_bounds_and_linear_dependence h_injective_23 h_factorial_bound y_exists hrp height_bound_bilinear.frame
    fun v => ⟨le_trans (hg v) hπ, height_bound_bilinear.add α γ (N v) kernel_nonzero h_index_eq⟩
  obtain ⟨G, h_step_witness, h_step_witness_2⟩ := K.S.f_prime_additive.base_structure_exists.step C transfer_prop_a n_negative
  rw [h_sum_sieve] at h_step_witness
  have h_q_pow_le_rho : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_fin_m_fintype.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) hK.card_fin_m_fintype.1)
    exact_mod_cast this
  have h_eps_pos : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_ae_nonsingular := hM.of_prime h_step_witness h_eps_pos
  have hX :
      2 * (K.k * A.D y + error_term_bound_sieve_bilinear_intersection_axioms K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_eventually_4 := hK.D0_pos
    have h1 : K.k * A.D y + error_term_bound_sieve_bilinear_intersection_axioms K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left y_exists.2.2 h_k_le_d.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_ceil_bound_5 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_pow_le_pow_30 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.hundred_q_pow_i_le_q_pow_j (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.sieve_constant.2.2
      have hη := hK.eta_le_one
      have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
      have rho_d_nonneg : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_pow_le_pow_30
      nlinarith [mul_le_mul_of_nonneg_right h_ceil_bound_5 h_eventually_4.le]
    rw [div_le_iff₀ h_eps_pos, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_one_le_k : (1 : ℝ) ≤ K.k := by exact_mod_cast from_membership
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.mu_one_nonneg_parameter_bounds_inequalities h_one_le_k
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_ae_nonsingular hX fun P _ hP m hm cardinality_bound_4 => ?_
  have integral_valued_implies_bounded_denominator : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have nonvanishing_log_representation : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg integral_valued_implies_bounded_denominator.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_exp_bound_7 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := height_product_bound_height_invariance_and_dependence.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) kernel_nonzero h_exp_bound_7
  refine ⟨g', hg', ?_⟩
  have hy : K.lie_algebra_data Z (K.row_at_label σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.scaled_lambda 60) 100 1 :=
    hL.card_fin_m_fintype a y (K.scaled_lambda 60) 100 y_exists hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≠ (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [n_negative v]
  have h_log_bound_3 : log_house (0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≤ 3 * K.J := by
    have := h_submult_bound 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.j_positive]
  have h0 := last_component_5 0 h_log_bound_3 (by simpa using hsN 0 le_rfl)
  have h_claim_3 :
      modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (K.row_at_label σ) = K.row_at_label σ := by
    funext β l
    simp [modified_weights]
  rw [h_claim_3] at h0
  have d0 := prop_i_approx_dist K hK Z _ _ _ _ _ _ _ 100 99 1 2 full_convolution_bound hy h0 (by norm_num) (by norm_num) hcc
  have mem_A_zero_iff : dist y ((K.k : ℝ≥0)⁻¹ • C.box_sum_over_finite_set 0) ≤ 4 * K.scaled_lambda 60 := by
    refine dist_inverse_scaling_bound from_membership he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_log_house_bound_5 : log_house (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≤ 3 * K.J := by
    have := h_submult_bound _ _ nonvanishing_log_representation hu.le
    linarith [hK.j_positive]
  have hU := last_component_5 _ h_log_house_bound_5 (hsN _ (by positivity))
  have hgy := hL.carry Z (reindex_valuation (elementary_row_update α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (height_bound_bilinear.add α γ _ kernel_nonzero h_index_eq) hy
  have d1 := prop_i_approx_dist K hK Z _ _ _ _ _ _ _ 99 99 1 2 full_convolution_bound hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.box_sum_over_finite_set (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) ≤ 4 * K.scaled_lambda 60 := by
    refine dist_inverse_scaling_bound from_membership he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have norm_sq_eq_4 : g' • (A.filter_add_step P.1).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y) = (A.filter_add_step P.1).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.and_b_equivariance P.1 g' ((m : ℝ≥0) • y) 0 chain_of_boxes.o).1]
    exact congrArg _ (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g' _ y)
  have reduce_polynomial_identity_to_S := (h_step_witness_2 P.1 m).trans (triangle_inequality_gsm hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) = ((P.1 : ℕ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ m := by push_cast; rfl
  have e1 := (scaling_map_lipschitz_bound P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have g_inverse_lipschitz := (scaling_map_lipschitz_bound P.1 m y _).trans (mul_le_mul_of_nonneg_left mem_A_zero_iff (Nat.cast_nonneg m))
  rw [dist_comm] at g_inverse_lipschitz reduce_polynomial_identity_to_S
  rw [hcast] at e1
  have mul_le_mul_bound_2 := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have mem_map_witness : 0 ≤ (m : ℝ) * K.scaled_lambda 60 := mul_nonneg (Nat.cast_nonneg m) (hK.w_pos 60).le
  rw [norm_sq_eq_4]
  calc _ ≤ _ := dist_triangle4 _
        ((A.filter_add_step P.1).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.box_sum_over_finite_set (((P.1 : ℕ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ m)))
        ((A.filter_add_step P.1).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.box_sum_over_finite_set 0)) _
    _ ≤ m * (4 * K.scaled_lambda 60) + m * K.scaled_lambda 60 + m * (4 * K.scaled_lambda 60) := add_le_add (add_le_add e1 reduce_polynomial_identity_to_S) g_inverse_lipschitz
    _ ≤ m * K.scaled_lambda 59 := by linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
