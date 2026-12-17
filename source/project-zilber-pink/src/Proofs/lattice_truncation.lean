module
public import Proofs.rank_filtration_monotone
import Proofs.product_bound_cocycles
import Proofs.pull_basis_decomposition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace integral_element_structure
variable (𝔟 approx_extension : integral_element_structure M)
theorem const_theta_identity (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).cons_vector g q = singletons_iInf fun _ => S := cocycle_rotation_degree_bounds.const_theta_identity hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem monotone_truncation_map (q : ℕ) : Monotone fun e => ((𝔟.b e).preimage_2 (left_J_negation g e)).map (trunc K q e) :=
  cocycle_rotation_degree_bounds.truncation_monotone_cocycle_rotation_degree_bounds (cocycle_rotation_degree_bounds.p_adic_lift_bound 𝔟 hg) q
theorem degree_of_group_action (q : ℕ) : finite_strict_complete_distance.theta_log_map (𝔟.cons_vector g q) = q * 𝔟.rank_in_subset := cocycle_rotation_degree_bounds.degree_of_group_action 𝔟 hg q
theorem map_one_action_eq : (𝔟.cons_vector g 1).map (submodule_finite_support_basis K 1 0) = 𝔟.box_sum_over_finite_set (matrix_to_pair g) := cocycle_rotation_degree_bounds.map_one_action_eq 𝔟 hg
theorem map_trunc_compatibility_filtration_winding_number_lattice_3 {q q' : ℕ} (h : q ≤ q') : (𝔟.cons_vector g q').map (trunc K q q') = 𝔟.cons_vector g q := by
  simpa only [cocycle_rotation_degree_bounds.coincidence 𝔟 hg] using cocycle_rotation_degree_bounds.trunc_map_compatibility _ h
theorem shift_index_identity (q i : ℕ) : (𝔟.cons_vector g (q + i)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i) q (q + i)) = 𝔟.cons_vector g q := by
  simpa only [cocycle_rotation_degree_bounds.coincidence 𝔟 hg] using cocycle_rotation_degree_bounds.trunc_preimage_X_pow _ q i
theorem iterated_derivation_levitz_rule (r : K[X]) (q : ℕ) : (𝔟.cons_vector g q).map (poly_coeff_matrix_matrix_step_filtration_foundations r q q) ≤ 𝔟.cons_vector g q := by
  simpa only [cocycle_rotation_degree_bounds.coincidence 𝔟 hg] using cocycle_rotation_degree_bounds.map_trunc_self_bound _ r q
end
theorem monotone_in_lattice_order {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    𝔟.cons_vector g q ≤ approx_extension.cons_vector g q :=
  iSup_mono fun e => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (le_iff_forall_b_le.1 h e))
theorem tendsto_meet_intersection {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => finite_strict_complete_distance.theta_log_map (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).preimage_2 (trunc_times_inverse (g v) (q v) _)) -
      finite_strict_complete_distance.theta_log_map (𝔟.b e)) atTop (𝓝 (∑ v, finite_strict_complete_distance.theta_log_map (M := M) (𝔟.cons_vector (g v) (q v) ⊓ Λ v))) :=
  cocycle_rotation_degree_bounds.tendsto_meet_intersection 𝔟 q hg reduced_matrix_construction Λ
section
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
include hφ
theorem _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.measurable_card_app_eq (ι : Type) [Fintype ι] (A : M.Sub ι) : finite_strict_complete_distance.theta_log_map (M := N) (φ.app ι A) = finite_strict_complete_distance.theta_log_map A :=
  cocycle_rotation_degree_bounds.measurable_card_app_eq φ hφ A
theorem hom_app_unit (p : K × K) : (𝔟.hom φ).box_sum_over_finite_set p = φ.app Unit (𝔟.box_sum_over_finite_set p) :=
  (iSup_congr fun _ => (φ.eval_map_commutes_group_action_estimates _ _).symm).trans (cocycle_rotation_degree_bounds.phi_app_iSup φ hφ _).symm
theorem hom_app_fin (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).cons_vector g q = φ.app (Fin q) (𝔟.cons_vector g q) := by
  exact (iSup_congr fun e => by rw [φ.eval_map_commutes_group_action_estimates, φ.reindex_t_app]; rfl).trans (cocycle_rotation_degree_bounds.phi_app_iSup φ hφ _).symm
theorem hom_preserves_invariants : (𝔟.hom φ).rank_in_subset = 𝔟.rank_in_subset ∧ ((𝔟.hom φ).bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ (𝔟.hom φ).digit_weighted_with_piecewise_gamma = 𝔟.digit_weighted_with_piecewise_gamma :=
  cocycle_rotation_degree_bounds.cocycle_determines_invariants fun e => cocycle_rotation_degree_bounds.measurable_card_app_eq φ hφ (𝔟.b e)
end
theorem gl_action_on (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.gamma_order_equiv γ).box_sum_over_finite_set p = 𝔟.box_sum_over_finite_set (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => by
    change ((𝔟.b e).map (left_J_negation (γ : Matrix (Fin 2) (Fin 2) K) e)).map _ = _
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matrix_map_vec_mul]
theorem gl_action_right_mul_invariance (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.gamma_order_equiv γ).cons_vector (g * γ) q = 𝔟.cons_vector g q :=
  iSup_congr fun e => by
    change (((𝔟.b e).map (left_J_negation (γ : Matrix (Fin 2) (Fin 2) K) e)).preimage_2 _).map _ = _
    rw [mul_anti, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, cocycle_rotation_degree_bounds.comap_map_id_of_invertible (matrix_map_det_nonzero γ.det_ne_zero e)]
theorem basis_transform_preserves_invariants (γ : GL (Fin 2) K) :
    (𝔟.gamma_order_equiv γ).rank_in_subset = 𝔟.rank_in_subset ∧ ((𝔟.gamma_order_equiv γ).bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ (𝔟.gamma_order_equiv γ).digit_weighted_with_piecewise_gamma = 𝔟.digit_weighted_with_piecewise_gamma :=
  cocycle_rotation_degree_bounds.cocycle_determines_invariants fun e =>
    cocycle_rotation_degree_bounds.rank_map_of_ker_trivial (cocycle_rotation_degree_bounds.ker_invertible_matrix_trivial (matrix_map_det_nonzero γ.det_ne_zero e)) _
theorem pull_map_point (Λ : chain_threshold_structure K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).box_sum_over_finite_set p = 𝔟.box_sum_over_finite_set (Λ.φ p.1, Λ.φ p.2) :=
  cocycle_rotation_degree_bounds.pull_map_point 𝔟 Λ hp
theorem pull_scales_by_q (Λ : chain_threshold_structure K) :
    (𝔟.pull Λ).rank_in_subset = 𝔟.rank_in_subset ∧ ((𝔟.pull Λ).bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ (𝔟.pull Λ).digit_weighted_with_piecewise_gamma = Λ.q * 𝔟.digit_weighted_with_piecewise_gamma :=
  ⟨cocycle_rotation_degree_bounds.pull_preserves_cocycle_rotation_degree_bounds_4 𝔟 Λ, cocycle_rotation_degree_bounds.pull_preserves_cocycle_rotation_degree_bounds_5 𝔟 Λ, cocycle_rotation_degree_bounds.pull_scales_by_q 𝔟 Λ⟩
theorem pull_factors_through (Λ : chain_threshold_structure K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).cons_vector (one_point_matrix_matrix_step_filtration_foundations s) n = compatible_family_truncated_gauge_approximation.pull Λ.q (𝔟.cons_vector (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s))) n := by
  rw [cocycle_rotation_degree_bounds.pull_factors_through 𝔟 Λ (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero), cocycle_rotation_degree_bounds.norm_up_pow_mul]
end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
