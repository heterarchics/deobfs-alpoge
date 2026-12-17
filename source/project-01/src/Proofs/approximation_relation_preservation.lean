module

public import Proofs.coefficient_vanishing_identities
public import Proofs.spectral_approximant_refinement
import Proofs.projective_line_action
import Proofs.onepoint_embedding_gl2
import Proofs.spectral_sum_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform shifted_map_pairing_identities

section integral_generator_norm
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : full_equivalence_data a}
theorem base_case_inequality_approximation_relation_fundamental (X : full_equivalence_data a) : paired_relation (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.H_dominates_image, f_h_dependent X 1, f_zero_in X 1, h_zero_in X 1⟩
theorem component_membership (h : all_four_evals_vanish G X) (i : ℕ) : X.pairwise_condition_abbreviation 0 (G.f i) ∧ X.pairwise_condition_abbreviation 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.equiv_f_v_orthogonality (dual_basis_finite_support 0) (by simp) (basis_ne_zero_x i) (.inl (by simp [hi.symm])), h.orthogonality_X_h_distinct_indices X hi⟩
theorem V_membership (h : all_four_evals_vanish G X) : X.pairwise_condition_abbreviation 0 G.V ∧ X.pairwise_condition_abbreviation 0 G.V' :=
  ⟨X.H_dominates_image.mirror_add h.1 h.2.2.1, X.H_dominates_image.mirror_add h.2.1 h.2.2.2⟩
theorem V_bound_inequality (G : full_equivalence_data a) (y : M.F) :
    codimension_irreducible_component_dimension_3 (G.f 1) (G.h 1) y ≤ codimension_irreducible_component_dimension_3 (G.f 0) (G.h 0) y + codimension_irreducible_component_dimension_3 G.V G.V' y := by
  rw [f_one_eq_h_zero_join_V, h_one_eq_f_zero_join_Vprime, codimension_irreducible_component_dimension_3, codimension_irreducible_component_dimension_3, codimension_irreducible_component_dimension_3]
  linarith [inner_add_le_right y (G.h 0) G.V, inner_add_le_right y (G.f 0) G.V']
theorem morphism_preserves_V_approximation_relation_fundamental_2 {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : d.perm_preserves_agreement_sets X X') :
    d.to_module_map X.V = X'.V ∧ d.to_module_map X.V' = X'.V' := by
  have f (i) : d.tosubmodule_morphism.to_module_map (X.f i) = X'.f i := (h.F (basis_ne_zero_x i)).symm
  have g (i) : d.tosubmodule_morphism.to_module_map (X.h i) = X'.h i := (h.H (dual_basis_finite_support i)).symm
  constructor
  · rw [V, V, equivariant_matroid_morphism.to_module_map, d_map_add _ (by rw [f, f, X.inner_product_zero, X'.inner_product_zero]), f, f]
  · rw [V', V', equivariant_matroid_morphism.to_module_map, d_map_add _ (by rw [g, g, X.orthogonality_eq, X'.orthogonality_eq]), g, g]
end integral_generator_norm

theorem one_point_action_preserves_relation (X : full_equivalence_data a) (t : OnePoint K) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' ((lift_to_probabilistic_independence_bounds X.midpoint_def).ef t) := by
  rw [z_eq_finSum_composition, eval_at_point_probabilistic_independence_bounds]
  exact distance_preserved_under_construction p _ _ t X.v_and_v_prime_orthogonal (prop_holds_on_embedded_onePoint fun s => by
    rw [finSum_toOnePoint_eval]; exact (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices s).1)

variable {X G : full_equivalence_data a} {ε : ℝ} {Φ : approximation_structure_probabilistic_independence_bounds X ε}
theorem phi_monotone_at_Z {η η' : ℝ} {Z : M.F} (h : Φ.transcendence_setup_transcendence_approximation_main η Z) (le : η ≤ η') : Φ.transcendence_setup_transcendence_approximation_main η' Z := fun morphism_evaluation_at_points =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (sup_det_nonneg Z)) _).trans (h morphism_evaluation_at_points)
theorem phi_monotone_unary {η η' : ℝ} (h : Φ.filter_structure_shift_lift_convexity η) (le : η ≤ η') : Φ.filter_structure_shift_lift_convexity η' := fun N φ hφ n n' hn hk =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (sup_det_nonneg n)) _).trans (h N φ hφ n n' hn hk)
theorem H0_norm_bound (Φ : approximation_structure_probabilistic_independence_bounds X ε) : hermitian_norm Φ.H₀ ≤ hermitian_norm X.compose_with_map + ε := by linarith [(abs_le.1 Φ.norm).2]
theorem b_norm_le_H0_norm (Φ : approximation_structure_probabilistic_independence_bounds X ε) : hermitian_norm Φ.b ≤ hermitian_norm Φ.H₀ := Φ.depends_on_union_smul.norm_limit_le_norm_first_term
theorem norm_bound_approximation_relation_fundamental (Φ : approximation_structure_probabilistic_independence_bounds X ε) : hermitian_norm Φ.trace_ball ≤ hermitian_norm X.compose_with_map + ε + (p + 1) / 2 * hermitian_norm (X.f 0) := by
  have h := shift_isometry Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [infop_zero_right, ← hermitian_norm, ← hermitian_norm, ← hermitian_norm, gauss_valuation_smul, X.H_dominates_image.F_variance_equals_norm] at h
  push_cast at h
  rw [approximation_structure_probabilistic_independence_bounds.trace_ball]
  linarith [b_norm_le_H0_norm Φ, H0_norm_bound Φ]

section Pos
variable (hΦ : ∀ Z, Φ.transcendence_setup_transcendence_approximation_main 0 Z)
include hΦ
theorem pairing_H0_nonpositive {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (h : X.pairwise_condition_abbreviation 0 n ∧ X.pairwise_condition_abbreviation 0 n')
    (star : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (X.F (one_point_to_finsupp s))) : codimension_irreducible_component_dimension_3 n n' Φ.H₀ ≤ 0 := by
  have sum : ∑ s, inner_product_def (X.F (one_point_to_finsupp s)) n + ∑ s, inner_product_def (X.F (one_point_to_finsupp s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.step_decomposition_iff _).1 (star s)
  rw [codimension_irreducible_component_dimension_3]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem height_f2_nonpositive (hc : all_four_evals_vanish X G) : codimension_irreducible_component_dimension_3 (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  pairing_H0_nonpositive hΦ (f_h_dependent G 2) (component_membership hc.symm 2) fun s =>
    hc.equiv_f_v_orthogonality (dual_basis_finite_support 2) (by simp) (one_point_map_nonzero_probabilistic_independence_bounds s) (.inl (by cases s <;> simp [one_point_to_finsupp]))
theorem pairing_V_Vprime_H0_nonpositive (hc : all_four_evals_vanish X G) : codimension_irreducible_component_dimension_3 G.V G.V' Φ.H₀ ≤ 0 :=
  pairing_H0_nonpositive hΦ G.v_and_v_prime_orthogonal (V_membership hc.symm) fun s => (hc.equiv_preserves_betweenness_with_vertices s).2.1
end Pos

theorem G_initial_condition_from_Psi {Ψ : approximation_structure_probabilistic_independence_bounds X.global_map ε} (hΨ : ∀ Z, Ψ.transcendence_setup_transcendence_approximation_main 0 Z) (hc : all_four_evals_vanish X G) :
    G.pairwise_condition_abbreviation 0 (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.trace_ball) := by
  have h := norm_preserving_map_preserves_shifted_map_pairing_identities_3 a (swap_as_eventually_basis_fixing_element p 0 1) (Ψ.successor_coefficients_vanish hc.global_map (height_f2_nonpositive hΨ hc.global_map) 0).2
  rw [swap_f_eq_h, swap_h_eq_f, swap_action_on_f, swap_action_on_h, zero_add, Equiv.swap_apply_right] at h
  exact h.symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
