import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2
import Proofs.submodule_coloring_predicate
import Proofs.pi_map_submodule_rank
import Proofs.step_function_convolution_2
import Proofs.eisenstein_lattice_prime_factors
import Proofs.lattice_step_functions
import Proofs.step_function_integration_2
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.normed_cone_structure

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant normed_smul_metric_space

private theorem addition_preserves_step_function_norm {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.is_rat_of ⊞₂ v.is_rat_of = (u ⊞₂ v).is_rat_of := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity,
    step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem quadratic_inequality_bound_main_implication_chain_2 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (kappa_injective : 0 ≤ k)
    (δ0 : 0 ≤ δ) (global_presentation_existence_conjecture_trivial : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have homomorphism_lift_via_surjection : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs kappa_injective
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have w_is_grade_zero : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg kappa_injective e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have val_transform_under_rational_map : k * e ≤ k := mul_le_of_le_one_right kappa_injective e1
  have e2_intertwining : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_delta_v_le : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem height_pair_bound_proof : prop_p_height_pair_bound := by
  intro trivial_opaque_structure_instance A d C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp left_kernel_of_one_minus_eps hδ hdist hb hX hY
  show (k : ℝ) * global_zeta_properties.epsilon_lift d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of + (k : ℝ) ^ 2 / 2 + δ * (2 * p_adic_norm_formula x.is_rat_of + k))
  have hX' : -global_zeta_properties.dual_weighted_def d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) ≤ X := hX
  have hY' : global_zeta_properties.dual_weighted_def d q Λ x ≤ Y := hY
  have log_dist_bound : Real.log q * dist p Λ ≤ J * (p_adic_norm_formula x.is_rat_of + δ) := hdist
  have hb' : Real.log q * (A.pl q).b x Λ + J * p_adic_norm_formula x.is_rat_of ^ 2 - δ * J * p_adic_norm_formula x.is_rat_of ≤ Real.log q * (A.pl q).b x p := by
    rw [← norm_sq_eq_sq_norm]; exact hb
  have hI : A.finite_step_range_condition ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) := (matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.lift_equiv hT).smul _
  have hIR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) R :=
    ((measure_minkowski_constructions.step_refinement_convolution.sub_unit_property T).smul k).mono (by simpa using hk)
  have sum_bounded_by_next_growth := trivial_opaque_structure_instance.exact.sum_bounded_by_next_growth A d q p hp
  have hind : global_zeta_properties.dual_weighted_def d q p ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) = -((k : ℝ) * global_zeta_properties.epsilon_lift d q p T) := by
    rw [sum_bounded_by_next_growth.1 T (k : ℝ≥0), NNReal.coe_natCast]
  have height_product_bound_height_invariance_and_dependence : global_zeta_properties.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) ≤
      global_zeta_properties.dual_weighted_def d q p x + global_zeta_properties.dual_weighted_def d q p ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) + C * R * Real.log (2 * R) :=
    sum_bounded_by_next_growth.2 C x ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) R hB hR hx hI hxR hIR
  have hlip : |global_zeta_properties.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) - global_zeta_properties.dual_weighted_def d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T)| ≤
      Real.log q * (p_adic_norm_formula (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of * dist p Λ) :=
    (trivial_opaque_structure_instance.exact.t2 A d q p Λ hp hΛ).2.1 _
  have h_abs_le_lower := (abs_le.1 hlip).1
  have hxp : global_zeta_properties.dual_weighted_def d q p x = global_zeta_properties.dual_weighted_def d q Λ x + Real.log q * ((A.pl q).b x Λ - (A.pl q).b x p) := by
    unfold global_zeta_properties.dual_weighted_def; ring
  have e1 : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ≤ 1 := by
    simpa using eisenstein_lattice_construction.le_R (measure_minkowski_constructions.step_refinement_convolution.sub_unit_property (M := A.M) T)
  have hV : (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of = x.is_rat_of ⊞₂ (k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of := by
    rw [← addition_preserves_step_function_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  have global_presentation_existence_conjecture_trivial : p_adic_norm_formula (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ^ 2 =
      p_adic_norm_formula x.is_rat_of ^ 2 + (k : ℝ) ^ 2 * p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ^ 2 + 2 * ((k : ℝ) * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of) := by
    rw [hV, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric x.is_rat_of, NNReal.coe_natCast, mul_pow]
  have hcs : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of ≤ p_adic_norm_formula x.is_rat_of * p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of :=
    (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_3 _ _).trans_eq (mul_comm _ _))
  set a := p_adic_norm_formula x.is_rat_of
  set v := p_adic_norm_formula (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of
  set e := p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of
  set s := fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of
  have a0 : 0 ≤ a := norm_nonneg_normed_cone_structure_3 _
  have v0 : 0 ≤ v := norm_nonneg_normed_cone_structure_3 _
  have e0 : 0 ≤ e := norm_nonneg_normed_cone_structure_3 _
  have kappa_injective : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := quadratic_inequality_bound_main_implication_chain_2 a0 v0 e0 e1 kappa_injective hδ global_presentation_existence_conjecture_trivial (by rw [mul_comm]; exact hcs)
  have h_mul_le_7 := mul_le_mul_of_nonneg_left key left_kernel_of_one_minus_eps
  have h_forall_k_j := mul_le_mul_of_nonneg_left log_dist_bound v0
  have valuation_ring_hom_prop : global_zeta_properties.dual_weighted_def d q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_approx_bound_13 : -global_zeta_properties.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) ≤ X + v * (J * (a + δ)) := by linarith
  have scaled_bound : (k : ℝ) * global_zeta_properties.epsilon_lift d q p T ≤
      global_zeta_properties.dual_weighted_def d q p x - global_zeta_properties.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) + C * R * Real.log (2 * R) := by linarith
  linarith

end bounded_height_framework.E.sieve_parameter_context
