module
public import Proofs.witt_vector_teichmuller_lift
public import Proofs.finsupp_transfer_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.adelic_cone_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

theorem adelic_point_membership_in_open_set (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0)
      (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have mem_v : cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) 0 =
      finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact filtration_basis_expansion.cone_coefficient_identity S ι hφ hU hUI ok hX (fun _ => r)
  show step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) 0)
    (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
  rw [mem_v, X.negation_witt_ring_over_predicate]
  exact finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ _ (X.sum_inr_zero_extension _).top_relation

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.adelic_cone_construction
