module

public import Proofs.spectral_approximant_refinement
public import Proofs.dynamical_sequence_convergence
public import Proofs.coefficient_vanishing_identities
import Proofs.approx_relation_transfer
import Proofs.shifted_proximity_bounds
import Proofs.spectral_sum_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform shifted_map_pairing_identities approximation_relation_fundamental
variable [IsAlgClosed K]
theorem approximation_existence_probabilistic_independence_bounds_2 (hM : M.top_val = 1) {ι : Type} [Fintype ι] (𝒢 : ι → full_equivalence_data a)
    (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : approximation_structure_probabilistic_independence_bounds (𝒢 i₀) ε) (Ψ : approximation_structure_probabilistic_independence_bounds (𝒢 i₀).global_map ε), Φ.filter_structure_shift_lift_convexity ε ∧ (∀ i, Φ.bounded_pairwise_condition (𝒢 i) ε) ∧
      inner_product_form Ψ.sig Ψ.interleaved_element_construction - ε ≤ inner_product_form Φ.sig (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.interleaved_element_construction) := by
  set X := 𝒢 i₀
  have hc : ∀ i, all_four_evals_vanish X (𝒢 i) := h i₀
  obtain ⟨η, hη, triangle_inequality_preserved_by_linear_functional⟩ := approximation_existence_finite hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_finite_partition, fibre⟩ := existence_of_approximant_with_properties hM X hη
  obtain ⟨j₂, h_approx_prop_2, h_approx⟩ := existence_of_approximant_with_properties hM X.global_map hε
  set B := norm_from_origin X.global_map.compose_with_map + ε + (p + 1) / 2 * norm_from_origin (X.global_map.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (norm_nonneg_normed_cone_structure_2 _) hε)
    (mul_nonneg (by positivity) (norm_nonneg_normed_cone_structure_2 _))
  obtain ⟨ϱ, h_kernel_cond, j, hj, j', hj', θ', h_theta_2, of_target⟩ := convergence_of_composite_sequence (p := p) hM (one_point_embedding_finset p K) (lift_along_embedding p X.midpoint_def) (base_case_inequality_approximation_relation_fundamental X)
    (f_h_dependent X 1).symm (prop_holds_on_embedded_onePoint fun s => by rw [finSum_toOnePoint_eval]; exact (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_finite_partition h_approx_prop_2)
  obtain ⟨Φ₀, H₀, pos, -, upper_range_set_is_closed⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_kernel_cond) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, psi_exists, pos', -, -⟩ := h_approx j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_kernel_cond) θ' h_theta_2
  rw [← z_eq_finSum_composition, ← shifted_vector_equals_mapped_expression hM, ← action_preserves_mapped_expression hM, ← H₀, ← psi_exists, ← approximation_structure_probabilistic_independence_bounds.sig, ← approximation_structure_probabilistic_independence_bounds.sig] at of_target
  obtain ⟨Φ, D, cut, small⟩ := triangle_inequality_preserved_by_linear_functional Φ₀
  refine ⟨Φ, Ψ, phi_monotone_unary (cut.upper_range_set_is_closed 0 upper_range_set_is_closed) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.convexity_inequality fun k => V_membership (h i k)).trans (pairing_V_Vprime_H0_nonpositive pos (hc i))
    have two := (cut.convexity_inequality fun k => component_membership (h i k) 2).trans (height_f2_nonpositive pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [V_bound_inequality (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.interleaved_element_construction
    have eval_with_bound : ∀ i, (𝒢 i).pairwise_condition_abbreviation 0 u := fun i => G_initial_condition_from_Psi pos' (hc i)
    have sum_val_inf := dist_shifted_le_dist _ (z_components_approximate_n (p := p) X.H_dominates_image j' 0 ϱ (eval_with_bound i₀)) (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)
    have realized_L_lipschitz := bregman_one_sided_lipschitz u ((choose_valuation_data p X.H_dominates_image j' 0 ϱ).map_gen_x.to_module_map (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) Φ₀.sig
    have err : norm_from_origin u * dist ((choose_valuation_data p X.H_dominates_image j' 0 ϱ).map_gen_x.to_module_map (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, norm_preserving_map_preserves_norm]
      exact (mul_le_mul (norm_bound_approximation_relation_fundamental Ψ) of_target dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [dist_symm_normed_cone_structure u, dist_symm_normed_cone_structure u] at realized_L_lipschitz
    rw [cut.sig hc (pairing_V_Vprime_H0_nonpositive pos X.equiv_relation_reflexive), ← action_preserves_distance_shifted_map_pairing_identities a (swap_as_eventually_basis_fixing_element p 0 1)]
    linarith [cut.mirror_inner_product_nonpos eval_with_bound Φ₀.sig]
theorem approximation_transfer_probabilistic_independence_bounds (hM : M.top_val = 1) (d : equivariant_matroid_morphism a b) {X : full_equivalence_data a} {X' : full_equivalence_data b} (hX : d.perm_preserves_agreement_sets X X')
    (z : N.F) (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : approximation_structure_probabilistic_independence_bounds X ε) (Ψ : approximation_structure_probabilistic_independence_bounds X.global_map ε), (∀ Z, Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 ε Z) ∧ (∀ Y, Φ.tree_node_tree_pullback_submodule ε Y) ∧ (∀ Z, Ψ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 ε Z) ∧
      (∀ Y, Ψ.tree_node_tree_pullback_submodule ε Y) ∧ inner_product_form (d.to_module_map (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) z - ε ≤ inner_product_form (d.to_module_map Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := morphism_preserves_V_approximation_relation_fundamental_2 hX
  obtain ⟨j_lower_bound, h_section_10⟩ := lower_bound_via_homomorphism_image hM (base_case_inequality_approximation_relation_fundamental X) (f_h_dependent X 1).symm (lift_to_probabilistic_independence_bounds X.midpoint_def) (one_point_action_preserves_relation X) (0 : K)
    d.tosubmodule_morphism (hV ▸ hV' ▸ X'.v_and_v_prime_orthogonal :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, h_finite_partition, fibre⟩ := existence_of_approximant_with_properties hM X hε
  obtain ⟨j₂, h_approx_prop_2, h_approx⟩ := existence_of_approximant_with_properties hM X.global_map hε
  obtain ⟨θ, hθ, θ', h_theta_2, le⟩ := h_section_10 (max j_lower_bound (max h_finite_partition h_approx_prop_2)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, fibre_property, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left h_finite_partition h_approx_prop_2)) θ hθ
  obtain ⟨Ψ, psi_exists, pos', var', -⟩ := h_approx _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right h_finite_partition h_approx_prop_2)) θ' h_theta_2
  rw [← shifted_vector_equals_mapped_expression hM, ← action_preserves_mapped_expression hM, ← fibre_property, ← psi_exists] at le
  exact ⟨Φ, Ψ, fun Z => phi_monotone_at_Z (pos Z) hε.le, var, fun Z => phi_monotone_at_Z (pos' Z) hε.le, var', le⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
