module

public import Proofs.approximant_extension
public import Proofs.asymptotic_distance_convergence
public import Proofs.normed_cone_level_properties
import Proofs.approximation_relation_properties
import Proofs.orthogonal_map_distance
import Proofs.isometry_action_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform shifted_map_pairing_identities approximation_relation_fundamental
variable [IsAlgClosed K]
theorem existence_approximate_map_for_family (hM : M.lift_sum_formula = 1) {ι : Type} [Fintype ι] (𝒢 : ι → full_equivalence_data a)
    (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : approximation_structure_probabilistic_independence_bounds (𝒢 i₀) ε) (Ψ : approximation_structure_probabilistic_independence_bounds (𝒢 i₀).dual_rep ε), Φ.filter_structure_shift_lift_convexity ε ∧ (∀ i, Φ.bounded_pairwise_condition (𝒢 i) ε) ∧
      fin_sum_inclusion Ψ.sig Ψ.reindex_family_via_equiv_structure_transfer_via_reindexing - ε ≤ fin_sum_inclusion Φ.sig (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.reindex_family_via_equiv_structure_transfer_via_reindexing) := by
  set X := 𝒢 i₀
  have hc : ∀ i, all_four_evals_vanish X (𝒢 i) := h i₀
  have hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.h 1) (X.f 1) := (dual_pair_predicate_holds X 1).symm
  obtain ⟨η, hη, linear_functional_nonneg_on_metrics⟩ := approximation_finite_set hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_finite_partition, vanishing_eventually⟩ := exists_approximant_with_properties hM X hη
  obtain ⟨j₂, h_approx_prop, h_nonzero_vanishing⟩ := exists_approximant_with_properties hM X.dual_rep hε
  obtain ⟨B, hB, h_extra_bound_2⟩ : ∃ B > 0, p_adic_norm_formula X.dual_rep.compose_with_map + ε + (p + 1) / 2 * p_adic_norm_formula (X.dual_rep.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, h_kernel_cond, j, hj, j', hj', θ', h_theta_4, Z_satisfies_relation⟩ := distance_approximation_with_parameters hM (one_point_embedding_finset p K) (lift_along_embedding p X.half_sum_def) (full_equivalence_data_implies_paired_relation X)
    hβ (prop_holds_on_one_point_K_via_embedding fun s => by rw [embedding_eval_at_s]; exact (X.reflexive_bounded_linear_combination_extremality.equivalent_pair_V_orthogonality s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_finite_partition h_approx_prop)
  obtain ⟨Φ₀, frac_ring_lift, convex_hull_map, -, last_component_2⟩ := vanishing_eventually j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_kernel_cond) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, h_remainder_19, -⟩ := h_nonzero_vanishing j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_kernel_cond) θ' h_theta_4
  obtain ⟨Φ, D, cut, small⟩ := linear_functional_nonneg_on_metrics Φ₀
  refine ⟨Φ, Ψ, phi_property_monotone (cut.u_range_countable 0 last_component_2) hε.le, fun i n hn => ?_, ?_⟩
  · interval_cases n
    · exact small i (Finset.mem_univ i)
    · linarith [weight_subadditivity_approximation_relation_fundamental (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
        cut.approximation_H0_inequality fun k => membership_of_V (h i k), bilinear_form_V_nonpositive convex_hull_map (hc i)]
    · linarith [cut.approximation_H0_inequality fun k => membership_of_generators (h i k) 2, bilinear_f2_nonpositive convex_hull_map (hc i)]
  have hd : dist ((choose_valuation_data p X.weight_inverse_exists j' 0 ϱ).map_gen_x.to_module_map (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.H₀, frac_ring_lift, shifted_eval_equals_transformed hM X, approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.H₀, hΨ, action_preserves_transformed_eval hM X hβ]
    exact Z_satisfies_relation
  set c := choose_valuation_data p X.weight_inverse_exists j' 0 ϱ
  set u := a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.reindex_family_via_equiv_structure_transfer_via_reindexing
  set w := a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig
  have hn : p_adic_norm_formula u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_preserving_map_preserves_norm a (swap_as_eventually_basis_fixing_element p 0 1) Ψ.reindex_family_via_equiv_structure_transfer_via_reindexing, height_bound_approximation_relation_fundamental Ψ]) hε.le
  rw [← action_preserves_distance_shifted_map_pairing_identities a (swap_as_eventually_basis_fixing_element p 0 1), cut.sig hc (bilinear_form_V_nonpositive convex_hull_map X.reflexive_bounded_linear_combination_extremality)]
  linarith [inner_product_monotone_under_map c (relation_preserved_under_construction_probabilistic_independence_bounds X.weight_inverse_exists j' 0 ϱ (G_satisfies_condition_from_Psi h_remainder_19 (hc i₀))) w, hermitian_trace_form_symmetric u Φ₀.sig,
    inner_lipschitz_in_second_arg u (c.map_gen_x.to_module_map w) Φ₀.sig, hermitian_trace_form_symmetric u (c.map_gen_x.to_module_map w), mul_le_mul_of_nonneg_left hd
    (norm_nonneg_normed_cone_structure_3 u), cut.determinant_increases_distance (fun i => G_satisfies_condition_from_Psi h_remainder_19 (hc i)) Φ₀.sig]

theorem existence_approximate_map_for_distance (hM : M.lift_sum_formula = 1) (d : equivariant_matroid_morphism a b) {X : full_equivalence_data a} {X' : full_equivalence_data b}
    (hX : d.perm_preserves_agreement_sets X X') (z : N.F) (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : approximation_structure_probabilistic_independence_bounds X ε) (Ψ : approximation_structure_probabilistic_independence_bounds X.dual_rep ε), (∀ Z, Φ.transcendence_setup_transcendence_approximation_main ε Z) ∧ (∀ Y, Φ.tree_node_tree_pullback_submodule ε Y) ∧ (∀ Z, Ψ.transcendence_setup_transcendence_approximation_main ε Z) ∧
      (∀ Y, Ψ.tree_node_tree_pullback_submodule ε Y) ∧ fin_sum_inclusion (d.to_module_map (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) z - ε ≤ fin_sum_inclusion (d.to_module_map Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := morphism_preserves_V_approximation_relation_fundamental_3 hX
  have ho := X'.V_V_prime_orthogonal
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨j_lower_bound, off⟩ := evaluation_approximation_bound_probabilistic_independence_bounds hM (full_equivalence_data_implies_paired_relation X) (dual_pair_predicate_holds X 1).symm _ (height_one_point_eq X) (0 : K)
    d.tochain_transfer_class ho z hz hε
  obtain ⟨j₁, h_finite_partition, vanishing_eventually⟩ := exists_approximant_with_properties hM X hε
  obtain ⟨j₂, h_approx_prop, h_nonzero_vanishing⟩ := exists_approximant_with_properties hM X.dual_rep hε
  obtain ⟨θ, hθ, θ', h_theta_4, hle⟩ := off (max j_lower_bound (max h_finite_partition h_approx_prop)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := vanishing_eventually _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, h_remainder_19, h_psi_prop_2, -⟩ := h_nonzero_vanishing _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' h_theta_4
  refine ⟨Φ, Ψ, fun Z => phi_monotone_at_Z (pos Z) hε.le, var, fun Z => phi_monotone_at_Z (h_remainder_19 Z) hε.le, h_psi_prop_2, ?_⟩
  rw [approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.H₀, approximation_structure_probabilistic_independence_bounds.H₀, hΦ, hΨ, shifted_eval_equals_transformed hM X, action_preserves_transformed_eval hM X (dual_pair_predicate_holds X 1).symm]
  exact hle

end entropy_decomposition_determinant.probabilistic_independence_bounds
