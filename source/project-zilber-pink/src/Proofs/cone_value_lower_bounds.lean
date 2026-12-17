module
public import Proofs.weighted_integral_cone
public import Proofs.kernel_equivariance_local
public import Proofs.sieve_pairing_bounds
public import Proofs.zmod_independence_vanishing
public import Proofs.cone_integral_sieve
public import Proofs.approximation_error_bound
public import Proofs.error_amplification_sieve
import Proofs.cone_variance_inequality
import Proofs.zmod_lift_equidistribution
import Proofs.antipodal_normed_cone
import Proofs.vojta_zmod_two_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.cone_value_approximation {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) :
    |fin_sum_inclusion (J.Y X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant X) - single_weight_integral_sum sc.n a| ≤ 100 * sc.e * sc.T :=
  J.single_char_sum_approximation w hX

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) {X : saturation_set → ZMod q}
    (hX : proper_analytic_action_data X) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ fin_sum_inclusion (J.Y X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.degree_bound_under_map_over_morphism
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have h_sc_le : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
  have one_lt_e : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt valuation_subring_integral.le
  have h_nonzero_action : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_mul_le_16 : 1 ≤ √sc.T := by linarith
  have sqrt_bound_5 : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds h_mul_le_16 he one_lt_e hN2
  rw [hsq] at hFa
  have a_sq_le_j := J.approx X hX
  have hM := J.distance_bound_under_section w hX one_point_weighted_sum_probabilistic_independence_bounds
  have h_r_ne_zero_3 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_r_le_four_n : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have bound_le_m : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have h_log_cubed_eq_3 := entropy_fraction_lt_one (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT h_ideal_gen_prop he he1 sc.scale_bound h_r_ne_zero_3 h_r_le_four_n
    (by positivity) bound_le_m rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have h_u_pos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have h_bound_ineq := (by linarith : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.pairing_lower_bound_via_distance a_sq_le_j hFa he hS1 hS2 hK0 sc.ω hM h_bound_ineq
  have z_sub_x_ne_zero : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have valuation_subring_integrality_7 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_subring_integrality_7]]
    exact Real.sqrt_sq he.le
  have zmod_two_2 : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  rw [z_sub_x_ne_zero, zmod_two_2] at key
  have h_poly_coeff_nonneg : 0 ≤ p_adic_norm_formula (J.Y X) := norm_nonneg_normed_cone_structure_3 _
  have hA : p_adic_norm_formula (J.Y X) ≤ 2 * √sc.T := J.ball_bounds w hX
  have h_alg_indep_apply : 0 ≤ H Z := by rw [← zmod_two_2]; positivity
  have pfaffian_as_determinant_of_submatrix : √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) := Real.sqrt_nonneg _
  have norm_sq_bound_4 : (p_adic_norm_formula (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, one_lt_e]) 2
  have h_exp_bound_5 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have h_unit_valuation : √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have h_sub_ne_zero : (p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have sq_expand : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [sq_expand]
      linarith only [norm_sq_bound_4, h_exp_bound_5, hH, sqrt_bound_5, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_sub_ne_zero
  have exp_nilpotent_intertiner : (sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have h_respects_complexes : √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      p_adic_norm_formula (J.Y X) ^ 2 + 2 * (p_adic_norm_formula (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [pfaffian_as_determinant_of_submatrix]; ring
  have h1 : p_adic_norm_formula (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_unit_valuation he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_sc_le he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right sqrt_bound_5 he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_ratio_nonneg_3 : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, exp_nilpotent_intertiner, h_respects_complexes, h1, h2, h3, h4, h5, h_ratio_nonneg_3]

set_option maxHeartbeats 800000 in
theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_b {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) {X : saturation_set → ZMod q}
    (hX : proper_analytic_action_data X) (B : partition_block) (hB : p_adic_norm_formula (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ sc.T ^ 2) :
    -single_weight_integral_sum sc.n a - 100 * sc.e * sc.T ^ 2 ≤ fin_sum_inclusion (J.Y X) (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.degree_bound_under_map_over_morphism
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have h_sc_le : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
  have one_lt_e : sc.e ≤ 1 := by linarith
  have hnn : p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) = p_adic_norm_formula (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) :=
    (antipodal_properties (partition_block.weight_inverse_exists (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B)).1
  have hN : p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ≤ sc.T := by
    rw [hnn]
    have h0 := norm_nonneg_normed_cone_structure_3 (B.top w.A.toadmissible_structure_entropy_decomposition_determinant)
    nlinarith
  have valuation_bound_submodule_2 : 0 ≤ p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := norm_nonneg_normed_cone_structure_3 _
  have hFa := bracket_predicate_bound w B analytic_approx_3 he one_lt_e hN
  have a_sq_le_j := J.approx X hX
  have hM := J.jacobian_distance_inequality w hX B
  have h_r_ne_zero_3 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_log_cubed_eq_3 := entropy_fraction_lt_one (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_ideal_gen_prop he he1 sc.scale_bound h_r_ne_zero_3 le_rfl
    (by positivity) (le_refl (2000 * (sc.T + 1))) rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have h_u_pos : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have h_bound_ineq := (by linarith : sc.e + (sc.G + 2000 * (sc.T + 1) + 2000 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.pairing_lower_bound_via_distance a_sq_le_j hFa he hS1 hS2 hK0 sc.ω hM h_bound_ineq
  have z_sub_x_ne_zero : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have valuation_subring_integrality_7 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_subring_integrality_7]]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero] at key
  have omega1_relation : 0 ≤ single_weight_integral_sum sc.n a := by
    unfold single_weight_integral_sum
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have h_poly_coeff_nonneg : 0 ≤ p_adic_norm_formula (J.Y X) := norm_nonneg_normed_cone_structure_3 _
  have hA : p_adic_norm_formula (J.Y X) ≤ 2 * √sc.T := J.ball_bounds w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt valuation_subring_integral.le
  have h_nonzero_action : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have sqrt_bound_5 : √sc.T ≤ sc.T / 10 := by nlinarith
  have place_log_norm_bound : single_weight_integral_sum sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.cone_value_approximation w hX
    have h_continuous_on_4 : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (ZMod q)) := entropy_upper_bound_log_card hX.1
      rw [ZMod.card] at h1
      exact h1.trans J.log_q_le_t
    have log_lead_exists : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant X) ^ 2 = H X := norm_sq_W_eq_H hX.1
    have finite_place_eq : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : fin_sum_inclusion (J.Y X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (fin_sum_inclusion (J.Y X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant X))
      have hcs' := inner_le_norm_mul_norm_normed_cone_structure_3 (J.Y X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant X)
      have H_product_rule : p_adic_norm_formula (J.Y X) * p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA finite_place_eq (norm_nonneg_normed_cone_structure_3 _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have lam_ge_hundred : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + 2 * single_weight_integral_sum sc.n a) with h_s_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = (p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + 2 * single_weight_integral_sum sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [omega1_relation]))
  have h_unit_valuation : s ≤ 2 * sc.T := by
    have norm_sq_bound_4 : (p_adic_norm_formula (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, one_lt_e]) 2
    have h_exp_bound_5 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ valuation_bound_submodule_2 hN 2
    have h_sub_ne_zero : (p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + 2 * single_weight_integral_sum sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have h_indep_family_2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [norm_sq_bound_4, h_exp_bound_5, hN2, place_log_norm_bound, sqrt_bound_5]
    rw [h_s_def, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_sub_ne_zero
  have exp_nilpotent_intertiner : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have h_respects_complexes : s ^ 2 = p_adic_norm_formula (J.Y X) ^ 2 + 2 * (p_adic_norm_formula (J.Y X) * sc.e) + sc.e * sc.e +
      p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + 2 * single_weight_integral_sum sc.n a := by rw [pfaffian_as_determinant_of_submatrix]; ring
  have h1 : p_adic_norm_formula (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_unit_valuation he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_sc_le he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right sqrt_bound_5 he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left analytic_approx_3 valuation_subring_integral.le; linarith) he.le
    linarith
  have reduction_coordinate_height_dichotomy : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left analytic_approx_3 he.le
    linarith
  have h_ratio_nonneg_3 : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, exp_nilpotent_intertiner, h_respects_complexes, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h_ratio_nonneg_3, e1, e2]

end additive_combinatorics_sieve
