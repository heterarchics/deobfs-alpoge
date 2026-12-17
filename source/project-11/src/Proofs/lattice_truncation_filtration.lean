module

public import Proofs.lattice_valuation_filtration
import Proofs.block_matrix_sigma_submodule
import Proofs.pull_basis_cocycle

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
    (const S).truncation_submodule g q = singletons_iInf fun _ => S := cocycle_rotation_degree_bounds.const_theta_identity hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem monotone_truncation_map (q : ℕ) : Monotone fun e => ((𝔟.b e).reindex_T (matrix_to_companion_matrix g e)).map (trunc K q e) :=
  cocycle_rotation_degree_bounds.truncation_map_monotone (cocycle_rotation_degree_bounds.adjoin_subalgebra 𝔟 hg) q
theorem basis_map_formula (q : ℕ) : finite_strict_complete_distance.log_cubed_bound (𝔟.truncation_submodule g q) = q * 𝔟.rank_in_subset := cocycle_rotation_degree_bounds.basis_map_formula 𝔟 hg q
theorem basis_map_one_eq : (𝔟.truncation_submodule g 1).map (single_entry_row K 1 0) = 𝔟.support_pair (matrix_to_pair g) := cocycle_rotation_degree_bounds.basis_map_one_eq 𝔟 hg
theorem map_trunc_compatibility_filtration_winding_number_lattice_2 {q q' : ℕ} (h : q ≤ q') : (𝔟.truncation_submodule g q').map (trunc K q q') = 𝔟.truncation_submodule g q :=
  cocycle_rotation_degree_bounds.sup_submodule_truncation_compatibility (cocycle_rotation_degree_bounds.adjoin_subalgebra 𝔟 hg) h
theorem eval_X_pow_trunc (q i : ℕ) : (𝔟.truncation_submodule g (q + i)).reindex_T (poly_shift_matrix (X ^ i) q (q + i)) = 𝔟.truncation_submodule g q :=
  cocycle_rotation_degree_bounds.sup_submodule_shift_identity (cocycle_rotation_degree_bounds.adjoin_subalgebra 𝔟 hg) q i
theorem map_le_self_filtration_winding_number_lattice_2 (r : K[X]) (q : ℕ) : (𝔟.truncation_submodule g q).map (poly_shift_matrix r q q) ≤ 𝔟.truncation_submodule g q :=
  cocycle_rotation_degree_bounds.polynomial_self_map_bound (cocycle_rotation_degree_bounds.adjoin_subalgebra 𝔟 hg) r q
end
theorem lattice_monotone_in_bound {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.truncation_submodule g q ≤ approx_extension.truncation_submodule g q :=
  iSup_mono fun e => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (h e))
theorem rank_limit_convergence {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).reindex_T (truncated_inverse_product (g v) (q v) _)) -
      finite_strict_complete_distance.log_cubed_bound (𝔟.b e)) atTop (𝓝 (∑ v, finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.truncation_submodule (g v) (q v) ⊓ Λ v))) :=
  cocycle_rotation_degree_bounds.rank_limit_convergence 𝔟 q hg reduced_matrix_construction Λ

section
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
include hφ
theorem _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.measurable_card_app_eq (ι : Type) [Fintype ι] (A : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A :=
  cocycle_rotation_degree_bounds.measurable_card_app_eq φ hφ A
theorem hom_map_point (p : K × K) : (𝔟.hom φ).support_pair p = φ.app Unit (𝔟.support_pair p) := by
  rw [support_pair, support_pair, cocycle_rotation_degree_bounds.app_iSup φ hφ]
  exact iSup_congr fun e => (φ.graded_component_homomorphism_compat _ _).symm
theorem hom_lattice_eq_app (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).truncation_submodule g q = φ.app (Fin q) (𝔟.truncation_submodule g q) := by
  rw [truncation_submodule, truncation_submodule, cocycle_rotation_degree_bounds.app_iSup φ hφ]
  exact iSup_congr fun e => by rw [φ.graded_component_homomorphism_compat, φ.reindex_t_app]; rfl
theorem hom_preserves_invariants : (𝔟.hom φ).rank_in_subset = 𝔟.rank_in_subset ∧ ((𝔟.hom φ).bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ (𝔟.hom φ).sup_value = 𝔟.sup_value :=
  cocycle_rotation_degree_bounds.cocycle_determines_invariants fun e => cocycle_rotation_degree_bounds.measurable_card_app_eq φ hφ (𝔟.b e)
end
theorem gl_action_on_point (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.F_gl_action_compat γ).support_pair p = 𝔟.support_pair (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map _ _ _).trans (by rw [matrix_map_vec_mul])
theorem gl_action_lattice_eq (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.F_gl_action_compat γ).truncation_submodule (g * γ) q = 𝔟.truncation_submodule g q := by
  refine iSup_congr fun e => congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.map _) ?_
  rw [charpoly_mul_reversal, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap]
  exact congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T _) (cocycle_rotation_degree_bounds.comap_map_id_of_invertible (charpoly_det_nonzero γ.det_ne_zero e) _)
theorem gl_preserves_invariants (γ : GL (Fin 2) K) :
    (𝔟.F_gl_action_compat γ).rank_in_subset = 𝔟.rank_in_subset ∧ ((𝔟.F_gl_action_compat γ).bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ (𝔟.F_gl_action_compat γ).sup_value = 𝔟.sup_value :=
  cocycle_rotation_degree_bounds.cocycle_determines_invariants fun e => cocycle_rotation_degree_bounds.rank_map_eq_rank_of_ker_trivial (cocycle_rotation_degree_bounds.ker_injective_matrix_is_bot (charpoly_det_nonzero γ.det_ne_zero e)) _
theorem pull_map_point (Λ : chain_threshold_structure K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).support_pair p = 𝔟.support_pair (Λ.φ p.1, Λ.φ p.2) :=
  cocycle_rotation_degree_bounds.pull_map_point 𝔟 Λ hp
theorem pull_scales (Λ : chain_threshold_structure K) :
    (𝔟.pull Λ).rank_in_subset = 𝔟.rank_in_subset ∧ ((𝔟.pull Λ).bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ (𝔟.pull Λ).sup_value = Λ.q * 𝔟.sup_value :=
  ⟨cocycle_rotation_degree_bounds.pull_preserves_cocycle_rotation_degree_bounds_2 𝔟 Λ, cocycle_rotation_degree_bounds.pull_preserves_cocycle_rotation_degree_bounds_3 𝔟 Λ, cocycle_rotation_degree_bounds.pull_scales 𝔟 Λ⟩
theorem pull_lattice_eq_scaled_pull (Λ : chain_threshold_structure K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).truncation_submodule (one_point_to_matrix_matrix_step_filtration_foundations s) n = good_tuple_structure_truncated_gauge_approximation.pull Λ.q (𝔟.truncation_submodule (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s))) n := by
  rw [cocycle_rotation_degree_bounds.up_frobenius, cocycle_rotation_degree_bounds.pull_lattice_eq_scaled_pull 𝔟 Λ (by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_2])]
end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
