module

public import Proofs.quadratic_embedding_construction
public import Proofs.isometry_action_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X G : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem nonpositive_implies_positive_cone {i : ℕ} {z : M.F} (h : codimension_irreducible_component_dimension_3 (G.f i) (G.h i) z ≤ 0) :
    G.pairwise_condition_abbreviation i z := (dual_pair_predicate_holds G i).zeta_triple_ordering_one (by unfold codimension_irreducible_component_dimension_3 at h; linarith)

theorem action_preserves_height {g : eventually_basis_fixing_subgroup p} {j : finsupp_zmod_p p} (hg : g.1 (e p 0) = j) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) Φ.H₀ = Φ.H j := by subst hg; exact Φ.module_map_eq g _ (basis_ne_zero_x 0)

theorem quadratic_form_invariant_on_fixed_points {z : M.F} (hz : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z = z) {j : finsupp_zmod_p p} (hj : j ≠ 0) :
    fin_sum_inclusion (Φ.H j) z = fin_sum_inclusion Φ.H₀ z := by
  obtain ⟨g, hg⟩ := exists_gamma_property hj
  simpa only [hz, action_preserves_height Φ hg] using action_preserves_distance_shifted_map_pairing_identities a (reindex_hom_x p nat_succ_embedding g) Φ.H₀ z

theorem H_phi_equals_f0 {j : finsupp_zmod_p p} (hj : j ≠ 0) : p_adic_norm_formula (Φ.H j) = p_adic_norm_formula Φ.H₀ := by
  obtain ⟨g, hg⟩ := exists_gamma_property hj
  simpa only [action_preserves_height Φ hg] using norm_preserving_map_preserves_norm a (reindex_hom_x p nat_succ_embedding g) Φ.H₀

theorem quadratic_form_at_base_point {j : finsupp_zmod_p p} (hj : j ≠ 0) : fin_sum_inclusion (Φ.H j) Φ.b = p_adic_norm_formula Φ.b ^ 2 :=
  (quadratic_form_invariant_on_fixed_points Φ Φ.action_fixes_b hj).trans (Φ.H_property.bregman_identity_at_center 0)

private theorem height_le_base_on_fixed_points {z : M.F} (hz : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z = z) :
    fin_sum_inclusion Φ.H₀ z ≤ fin_sum_inclusion Φ.b z :=
  Φ.H_property.limit_lower_bound_eventually (.of_forall fun n => (quadratic_form_invariant_on_fixed_points Φ hz (basis_ne_zero_x n)).ge)

theorem equality_from_sum_constraints {z z' : M.F} (hz : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z = z)
    (hz' : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z' = z')
    (le : fin_sum_inclusion Φ.b z + fin_sum_inclusion Φ.b z' ≤ 0) (h : fin_sum_inclusion Φ.H₀ z + fin_sum_inclusion Φ.H₀ z' = 0) : fin_sum_inclusion Φ.b z = fin_sum_inclusion Φ.H₀ z := by
  linarith [height_le_base_on_fixed_points Φ hz, height_le_base_on_fixed_points Φ hz']

theorem base_and_height_same_norm : Φ.b.step_mean = Φ.H₀.step_mean := by
  have key (c : ℝ) : c * Φ.H₀.step_mean ≤ c * Φ.b.step_mean := by
    rw [← step_function_structure_entropy_decomposition_determinant.pairing_const_left c Φ.b, hermitian_trace_form_symmetric]
    refine Φ.H_property.limit_lower_bound_eventually (.of_forall fun n => ?_)
    obtain ⟨g, hg⟩ := exists_gamma_property (basis_ne_zero_x (p := p) n)
    show _ ≤ fin_sum_inclusion (Φ.H (e p n)) _
    rw [hermitian_trace_form_symmetric, step_function_structure_entropy_decomposition_determinant.pairing_const_left, ← action_preserves_height Φ hg, norm_preserving_map_preserves_shifted_map_pairing_identities_2]
  linarith [key 1, key (-1)]

theorem cone_membership_propagates_to_height_j (h : G.pairwise_condition_abbreviation 0 Φ.H₀) {j : finsupp_zmod_p p} (hj : j ≠ 0) : G.pairwise_condition_abbreviation 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := exists_gamma_property hj
  simpa only [equivariance_on_f_zero, action_h_zero_is_fixed, action_preserves_height Φ hg] using relation_invariant_under_action a (reindex_hom_x p nat_succ_embedding g) h

theorem cone_membership_of_base (h : G.pairwise_condition_abbreviation 0 Φ.H₀) : G.pairwise_condition_abbreviation 0 Φ.b :=
  Φ.H_property.center_in_closed_convex_set (halfspace_nonempty (dual_pair_predicate_holds G 0)) (.of_forall fun n => cone_membership_propagates_to_height_j Φ h (basis_ne_zero_x n))

theorem pairing_b_at_Gf0_equals_pairing_H0_at_Gf0 (h : G.pairwise_condition_abbreviation 0 Φ.H₀) : fin_sum_inclusion Φ.b (G.f 0) = fin_sum_inclusion Φ.H₀ (G.f 0) :=
  equality_from_sum_constraints Φ (equivariance_on_f_zero G) (action_h_zero_is_fixed G) ((dual_pair_predicate_holds G 0).determinant_increases_distance _) ((dual_pair_predicate_holds G 0).theta_proportionality h)

section support_function_maximizer_membership
variable (h : G.pairwise_condition_abbreviation 2 Φ.H₀)
include h

theorem height_pair_evaluation {j v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hj : j ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ j = 0)
    (boolean_component_weight : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) (Φ.H j) ∧
      fin_sum_inclusion (Φ.H j) (G.H (comap_domain_linear nat_succ_embedding ψ)) = fin_sum_inclusion Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := exists_g_nonzero_j_character (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [boolean_component_weight])
  have hk := relation_invariant_under_action a (reindex_hom_x p nat_succ_embedding g) h
  rw [equivariance_on_f_shifted G g 1, equivariance_on_h_shifted G g 1, hg₁, hg₂, F_invariant_under_scaling G boolean_component_weight, action_preserves_height Φ hg₀] at hk
  exact ⟨hk, by rw [← action_preserves_distance_shifted_map_pairing_identities a (reindex_hom_x p nat_succ_embedding g) Φ.H₀ (G.h 2), equivariance_on_h_shifted G g 1, hg₂, action_preserves_height Φ hg₀]⟩

theorem h0_orthogonal_to_g_h2 : fin_sum_inclusion Φ.H₀ (G.h 2) = 0 := by
  have k (i : ℕ) := height_pair_evaluation Φ h (v := e p (i + 1)) (basis_ne_zero_x 0) (basis_vector_is_finite_support (i + 1))
    (by simp) (by simp)
  simp only [embed_shift_commutes, shift_embedding_commute] at k
  exact constant_value_is_zero G (nat_succ_embedding.trans nat_succ_embedding) (fun i => (k i).1) fun i => (k i).2

theorem joint_vanishing_and_relation_at_nonzero_index {j v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hj : j ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ j = 0)
    (boolean_component_weight : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) (Φ.H j) ∧ fin_sum_inclusion (Φ.H j) (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 :=
  (height_pair_evaluation Φ h hj hψ h0 boolean_component_weight).imp_right (·.trans (h0_orthogonal_to_g_h2 Φ h))

theorem relation_holds_for_basis_element {v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hψ : is_nonzero_vanishing_eventually p ψ) (boolean_component_weight : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) Φ.b :=
  Φ.H_property.center_in_closed_convex_set (halfspace_nonempty (relation_F_H_nonvanishing G hψ boolean_component_weight))
    (hψ.2.mono fun n hn => (joint_vanishing_and_relation_at_nonzero_index Φ h (basis_ne_zero_x n) hψ hn boolean_component_weight).1)

theorem g_holds_for_all_successors (i : ℕ) : G.pairwise_condition_abbreviation (i + 1) Φ.b := by
  simpa using relation_holds_for_basis_element Φ h (v := e p i) (basis_vector_is_finite_support i) (by simp)

theorem b_orthogonal_to_f_and_h {v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hψ : is_nonzero_vanishing_eventually p ψ) (boolean_component_weight : ψ v ≠ 0) :
    fin_sum_inclusion Φ.b (G.F (lmap_domain_finsupp nat_succ_embedding v)) = 0 ∧ fin_sum_inclusion Φ.b (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 := by
  have move {v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hψ : is_nonzero_vanishing_eventually p ψ) (boolean_component_weight : ψ v ≠ 0) :
      fin_sum_inclusion Φ.b (G.H (comap_domain_linear nat_succ_embedding ψ)) = fin_sum_inclusion Φ.b (G.h 1) := by
    obtain ⟨g, -, hg⟩ := exists_g_from_vanishing_character (v := (ψ v)⁻¹ • v) hψ (by simp [boolean_component_weight])
    simpa only [Φ.action_fixes_b, equivariance_on_h_shifted G g 0, hg] using action_preserves_distance_shifted_map_pairing_identities a (reindex_hom_x p nat_succ_embedding g) Φ.b (G.h 1)
  have h₁ : fin_sum_inclusion Φ.b (G.h 1) = 0 := constant_value_is_zero G nat_succ_embedding (g_holds_for_all_successors Φ h) fun i => by
    simpa using move (v := e p i) (basis_vector_is_finite_support i) (by simp)
  have hH := (move hψ boolean_component_weight).trans h₁
  exact ⟨by linarith [(relation_F_H_nonvanishing G hψ boolean_component_weight).pairing_antisymmetry_row_update_invariants (relation_holds_for_basis_element Φ h hψ boolean_component_weight)], hH⟩

theorem b_orthogonal_to_f_and_h_successors (i : ℕ) : fin_sum_inclusion Φ.b (G.f (i + 1)) = 0 ∧ fin_sum_inclusion Φ.b (G.h (i + 1)) = 0 := by
  simpa using b_orthogonal_to_f_and_h Φ h (v := e p i) (basis_vector_is_finite_support i) (by simp)

end support_function_maximizer_membership

end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
