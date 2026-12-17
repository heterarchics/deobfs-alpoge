module

public import Proofs.approximation_extension_compatibility
import Proofs.spectral_sum_isometry
import Proofs.step_indicator_integral_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data shifted_map_pairing_identities

theorem nonneg_from_step_nonneg {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (hx : x.step_mean = 0)
    (h : ∀ t, 0 ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (y.step t)) x) : 0 ≤ inner_product_form y x := by
  rw [step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t

theorem exists_equiv_quadratic_form (Q : single_map_equivalence_data a) (i : group_compatible_matroid_morphism a b) : ∃ Q' : single_map_equivalence_data b, ∀ v, Q'.F v = i.to_module_map (Q.F v) :=
  ⟨{ F v := i.to_module_map (Q.F v)
     module_map_equiv g d hd := by rw [← i.iso_map_commutes_with_equiv, Q.module_map_equiv g d hd]
     F_nnreal_smul c d hc := by rw [Q.F_nnreal_smul c d hc]
     mean := (isometry_preserves_component _ _ _).trans Q.mean
     inner_product_zero := (preserves_distance_matroid_filtration_valuation _ _ _ _).trans Q.inner_product_zero
     f_add_d_shifts_under_independent_pair := by simp only [group_compatible_matroid_morphism.to_module_map, ← isometry_preserves_addition_matroid_filtration_valuation, Q.f_add_d_shifts_under_independent_pair] }, fun _ => rfl⟩

theorem exists_group_element_matching_valuation {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (boolean_component_weight : dual_eval_map p 1 v = 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v ∧ finite_support_shift g (dual_eval_map p 0) = ψ ∧ finite_support_shift g (dual_eval_map p 1) = dual_eval_map p 1 := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![v, e p 1 - ψ (e p 1) • v] ![ψ, dual_eval_map p 1]
    (by simp [Fin.forall_fin_two, hψ, dual_basis_finite_support]) (by simp [Fin.forall_fin_two, h, boolean_component_weight])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩

theorem fixed_point_under_stabilizer (X : full_equivalence_data a) {z : M.F} (hz : ∀ g, finite_support_shift g (dual_eval_map p 1) = dual_eval_map p 1 → a.to_module_map g z = z)
    (h : X.pairwise_condition_abbreviation 0 z) {v ψ} (boolean_component_weight : dual_eval_map p 1 v = 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h' : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_group_element_matching_valuation (v := (ψ v)⁻¹ • v) (by simp [boolean_component_weight]) hψ (by simp [h'])
  have := norm_preserving_map_preserves_shifted_map_pairing_identities_3 a g h
  rwa [hz g h₂, X.module_map_equiv g _ (basis_ne_zero_x 0), X.module_map_eq g _ (dual_basis_finite_support 0), h₀, X.F_nnreal_smul _ _ (inv_ne_zero h'),
    show dual_eval_map p 0 ∘ₗ _ = ψ from h₁] at this

theorem comp_action_fixes_generator (Q : single_map_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (hg : finite_support_shift g (dual_eval_map p 1) = dual_eval_map p 1) :
    (a.comp (galois_action_hom p)).to_module_map g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [group_action_on_matroid.comp_coe_2, Q.module_map_equiv _ _ (basis_ne_zero_x 1), ← inverse_of_pairing_basis, galois_action_compat_phi g (dual_basis_finite_support 1), hg]

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
