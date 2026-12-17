module

public import Proofs.normed_cone_level_properties
public import Proofs.approximant_extension
import Proofs.euler_factorial_one_point
import Proofs.one_point_embedding_gl
import Proofs.isometry_action_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform shifted_map_pairing_identities

section integral_generator_norm
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : full_equivalence_data a}
theorem full_equivalence_data_implies_paired_relation (X : full_equivalence_data a) : paired_relation (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.top_relation, shifted_map_pairing_identities.dual_pair_predicate_holds X 1, one_point_action_gl_transform.holds_for_X_f X 1, one_point_action_gl_transform.holds_for_X_h X 1⟩
theorem membership_of_generators (h : all_four_evals_vanish G X) (i : ℕ) : X.pairwise_condition_abbreviation 0 (G.f i) ∧ X.pairwise_condition_abbreviation 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.equiv_relation_F_H_pairing (basis_vector_is_finite_support 0) (by simp) (basis_ne_zero_x i) (.inl (by simp; omega)),
    h.equiv_relation_H_H_pairing (basis_vector_is_finite_support 0) (by simp) (basis_vector_is_finite_support i) (.inl (by simp; omega))⟩
theorem membership_of_V (h : all_four_evals_vanish G X) : X.pairwise_condition_abbreviation 0 G.V ∧ X.pairwise_condition_abbreviation 0 G.V' :=
  ⟨X.top_relation.between_add_closed (membership_of_generators h 0).1 (membership_of_generators h 1).1,
    X.top_relation.between_add_closed (membership_of_generators h 0).2 (membership_of_generators h 1).2⟩
theorem weight_subadditivity_approximation_relation_fundamental (G : full_equivalence_data a) (y : M.F) :
    negative_inner_sum (G.f 1) (G.h 1) y ≤ negative_inner_sum (G.f 0) (G.h 0) y + negative_inner_sum G.V G.V' y := by
  rw [negative_inner_sum, negative_inner_sum, negative_inner_sum, one_point_action_gl_transform.f1_eq_h0_join_v, one_point_action_gl_transform.h1_eq_f0_join_v_prime]
  linarith [additive_pairing y (G.h 0) G.V, additive_pairing y (G.f 0) G.V']
theorem morphism_preserves_V_approximation_relation_fundamental_3 {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : d.perm_preserves_agreement_sets X X') :
    d.to_module_map X.V = X'.V ∧ d.to_module_map X.V' = X'.V' := by
  have hf i : d.tochain_transfer_class.to_module_map (X.f i) = X'.f i := (h.F (basis_ne_zero_x i)).symm
  have hh i : d.tochain_transfer_class.to_module_map (X.h i) = X'.h i := (h.H (basis_vector_is_finite_support i)).symm
  refine ⟨(inverse_isometry_additive_under_condition _ ?_).trans ?_, (inverse_isometry_additive_under_condition _ ?_).trans ?_⟩ <;>
    simp only [hf, hh, X.inner_product_zero, X'.inner_product_zero, X.orthogonality_eq, X'.orthogonality_eq, le_refl] <;> rfl

end integral_generator_norm

theorem height_one_point_eq (X : full_equivalence_data a) (t : OnePoint K) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' ((lift_to_probabilistic_independence_bounds X.half_sum_def).support_pair t) := by
  rw [eq_one_point_action_gl_transform]
  exact closeness_preserved_under_frobenius_sum p (one_point_embedding_finset p K) (lift_along_embedding p X.half_sum_def) t X.V_V_prime_orthogonal
    (prop_holds_on_one_point_K_via_embedding (P := fun v => step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' (lift_along_embedding p X.half_sum_def v)) fun s => by
      rw [embedding_eval_at_s]; exact (X.reflexive_bounded_linear_combination_extremality.equivalent_pair_V_orthogonality s).1)

variable {X G : full_equivalence_data a} {ε : ℝ} {Φ : approximation_structure_probabilistic_independence_bounds X ε}
theorem phi_monotone_at_Z {η η' : ℝ} {Z : M.F} (h : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 η Z) (le : η ≤ η') : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 η' Z := fun one_point_weighted_sum_probabilistic_independence_bounds =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (norm_nonneg_normed_cone_structure_3 Z)) _).trans (h one_point_weighted_sum_probabilistic_independence_bounds)
theorem phi_property_monotone {η η' : ℝ} (h : Φ.descent_target_property η) (le : η ≤ η') : Φ.descent_target_property η' :=
  fun N φ hφ n n' hn hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (norm_nonneg_normed_cone_structure_3 n)) _).trans (h N φ hφ n n' hn hk)
theorem h0_height_bound (Φ : approximation_structure_probabilistic_independence_bounds X ε) : norm_from_origin Φ.H₀ ≤ norm_from_origin X.compose_with_map + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem b_norm_le_H0_norm (Φ : approximation_structure_probabilistic_independence_bounds X ε) : norm_from_origin Φ.b ≤ norm_from_origin Φ.H₀ := Φ.H_property.center_norm_le_initial
theorem height_bound_approximation_relation_fundamental (Φ : approximation_structure_probabilistic_independence_bounds X ε) : norm_from_origin Φ.interleaved_element_construction ≤ norm_from_origin X.compose_with_map + ε + (p + 1) / 2 * norm_from_origin (X.f 0) := by
  have partial_unit_update : norm_from_origin Φ.interleaved_element_construction ≤ norm_from_origin Φ.b + norm_from_origin ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [norm_from_origin, approximation_structure_probabilistic_independence_bounds.interleaved_element_construction] using op_lipschitz Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [norm_smul_nnreal, X.top_relation.eq_norm_x] at partial_unit_update
  push_cast at partial_unit_update
  linarith [b_norm_le_H0_norm Φ, h0_height_bound Φ]

section Pos
variable (hΦ : ∀ Z, Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 0 Z)
include hΦ
theorem bilinear_form_nonpositive {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (h : X.pairwise_condition_abbreviation 0 n ∧ X.pairwise_condition_abbreviation 0 n')
    (star : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (X.F (one_point_to_finsupp s))) : negative_inner_sum n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (inner_product_form (X.F (one_point_to_finsupp s)) n + inner_product_form (X.F (one_point_to_finsupp s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ => (hn.step_partition_characterization _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [negative_inner_sum]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem bilinear_f2_nonpositive (hc : all_four_evals_vanish X G) : negative_inner_sum (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  bilinear_form_nonpositive hΦ (shifted_map_pairing_identities.dual_pair_predicate_holds G 2) (membership_of_generators hc.symm 2) fun s =>
    hc.equiv_relation_F_H_pairing (basis_vector_is_finite_support 2) (by simp) (one_point_embedding_nonzero s) (.inl (by cases s <;> simp [one_point_to_finsupp]))
theorem bilinear_form_V_nonpositive (hc : all_four_evals_vanish X G) : negative_inner_sum G.V G.V' Φ.H₀ ≤ 0 :=
  bilinear_form_nonpositive hΦ G.V_V_prime_orthogonal (membership_of_V hc.symm) fun s => (hc.equivalent_pair_V_orthogonality s).2.1

end Pos

theorem G_satisfies_condition_from_Psi {Ψ : approximation_structure_probabilistic_independence_bounds X.global_map ε} (hΨ : ∀ Z, Ψ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 0 Z) (hc : all_four_evals_vanish X G) :
    G.pairwise_condition_abbreviation 0 (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.interleaved_element_construction) := by
  have k := (Ψ.g_mem_successor_levels hc.global_map (bilinear_f2_nonpositive hΨ hc.global_map) 0).2
  simp only [full_equivalence_data.pairwise_condition_abbreviation, zero_add, f_eq_h_of_f, h_eq_f_of_h] at k
  have k' := shifted_map_pairing_identities.relation_invariant_under_action a (swap_as_eventually_basis_fixing_element p 0 1) k
  rw [one_point_action_gl_transform.swap_action_on_h, one_point_action_gl_transform.swap_action_on_X_f, Equiv.swap_apply_right] at k'
  exact k'.symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_relation_fundamental
