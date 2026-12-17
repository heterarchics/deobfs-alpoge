import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2
import Proofs.submodule_vanishing_filter
import Proofs.pi_submodule_lattice
import Proofs.convolution_step_sums
import Proofs.prime_factor_eisenstein
import Proofs.step_function_structure
import Proofs.step_function_copair_integral
import Proofs.sup_convolution_lattice
import Proofs.step_function_construction
import Proofs.normed_cone_structure_laws

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant normed_smul_metric_space

private theorem addition_preserves_step_function_norm {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem quadratic_inequality_bound_main_implication_chain_2 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (var_index_eq : 0 ≤ k)
    (δ0 : 0 ≤ δ) (global_presentation_existence_conjecture_trivial : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have homomorphism_lift_via_surjection : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs var_index_eq
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have kronecker_delta_index : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg var_index_eq e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have val_transform_under_rational_map : k * e ≤ k := mul_le_of_le_one_right var_index_eq e1
  have e2_intertwining : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_delta_v_le : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem main_result_85 : prop_p_height_pair_bound := by
  intro trivial_opaque_structure_instance A d C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp left_kernel_of_one_minus_eps hδ hdist hb hX hY
  show (k : ℝ) * compatible_shift_sequences.local_height d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean + (k : ℝ) ^ 2 / 2 + δ * (2 * hermitian_norm x.shift_by_neg_mean + k))
  have hX' : -compatible_shift_sequences.dual_weighted_def d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ≤ X := hX
  have hY' : compatible_shift_sequences.dual_weighted_def d q Λ x ≤ Y := hY
  have log_dist_bound : Real.log q * dist p Λ ≤ J * (hermitian_norm x.shift_by_neg_mean + δ) := hdist
  have hb' : Real.log q * (A.pl q).b x Λ + J * hermitian_norm x.shift_by_neg_mean ^ 2 - δ * J * hermitian_norm x.shift_by_neg_mean ≤ Real.log q * (A.pl q).b x p := by
    rw [← dist_self_eq_norm_sq]; exact hb
  have hI : A.finite_step_range_condition ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) := (adelic_structure.finite_step_range_condition.is_unit_of_is_unit_submodule hT).smul _
  have hIR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) R :=
    ((measure_minkowski_constructions.step_refinement_convolution.unit_sub_eval_eq_one T).smul k).mono (by simpa using hk)
  have bound_on_bind_one_pow_height_bound_parameters := trivial_opaque_structure_instance.exact.bound_on_bind_one_pow_height_bound_parameters A d q p hp
  have hind : compatible_shift_sequences.dual_weighted_def d q p ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) = -((k : ℝ) * compatible_shift_sequences.local_height d q p T) := by
    rw [bound_on_bind_one_pow_height_bound_parameters.1 T (k : ℝ≥0), NNReal.coe_natCast]
  have height_product_bound_height_invariance_and_dependence : compatible_shift_sequences.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ≤
      compatible_shift_sequences.dual_weighted_def d q p x + compatible_shift_sequences.dual_weighted_def d q p ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) + C * R * Real.log (2 * R) :=
    bound_on_bind_one_pow_height_bound_parameters.2 C x ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) R hB hR hx hI hxR hIR
  have hlip : |compatible_shift_sequences.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) - compatible_shift_sequences.dual_weighted_def d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)| ≤
      Real.log q * (hermitian_norm (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean * dist p Λ) :=
    (trivial_opaque_structure_instance.exact.t2 A d q p Λ hp hΛ).2.1 _
  have h_abs_le_lower := (abs_le.1 hlip).1
  have hxp : compatible_shift_sequences.dual_weighted_def d q p x = compatible_shift_sequences.dual_weighted_def d q Λ x + Real.log q * ((A.pl q).b x Λ - (A.pl q).b x p) := by
    unfold compatible_shift_sequences.dual_weighted_def; ring
  have e1 : hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean ≤ 1 := by
    simpa using eisenstein_lattice_construction.projective_height_bound (measure_minkowski_constructions.step_refinement_convolution.unit_sub_eval_eq_one (M := A.M) T)
  have hV : (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean = x.shift_by_neg_mean ⊞₂ (k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean := by
    rw [← addition_preserves_step_function_norm, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
  have global_presentation_existence_conjecture_trivial : hermitian_norm (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean ^ 2 =
      hermitian_norm x.shift_by_neg_mean ^ 2 + (k : ℝ) ^ 2 * hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean ^ 2 + 2 * ((k : ℝ) * inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean) := by
    rw [hV, norm_add_sq_2, gauss_valuation_smul, bregman_smul_right, dist_symm_normed_cone_structure x.shift_by_neg_mean, NNReal.coe_natCast, mul_pow]
  have hcs : inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean ≤ hermitian_norm x.shift_by_neg_mean * hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean :=
    (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans_eq (mul_comm _ _))
  set a := hermitian_norm x.shift_by_neg_mean
  set v := hermitian_norm (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean
  set e := hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean
  set s := inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean
  have a0 : 0 ≤ a := sup_det_nonneg _
  have v0 : 0 ≤ v := sup_det_nonneg _
  have e0 : 0 ≤ e := sup_det_nonneg _
  have var_index_eq : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := quadratic_inequality_bound_main_implication_chain_2 a0 v0 e0 e1 var_index_eq hδ global_presentation_existence_conjecture_trivial (by rw [mul_comm]; exact hcs)
  have h_mul_le_8 := mul_le_mul_of_nonneg_left key left_kernel_of_one_minus_eps
  have h_forall_k_j := mul_le_mul_of_nonneg_left log_dist_bound v0
  have valuation_ring_hom_prop : compatible_shift_sequences.dual_weighted_def d q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_approx_bound_8 : -compatible_shift_sequences.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ≤ X + v * (J * (a + δ)) := by linarith
  have scaled_bound : (k : ℝ) * compatible_shift_sequences.local_height d q p T ≤
      compatible_shift_sequences.dual_weighted_def d q p x - compatible_shift_sequences.dual_weighted_def d q p (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) + C * R * Real.log (2 * R) := by linarith
  linarith

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
