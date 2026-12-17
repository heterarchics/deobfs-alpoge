module

public import Proofs.probabilistic_extension_pairing
import Proofs.isometry_action_invariance
import Proofs.sign_function_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K}
  {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data shifted_map_pairing_identities
theorem nonneg_pairing_from_steps {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (hx : x.step_mean = 0)
    (h : ∀ t, 0 ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (y.step t)) x) : 0 ≤ inner_product_form y x := by
  rw [step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps]
  exact integral_nonneg fun t => by simpa [hx] using h t
theorem exists_functorial_map_on_quotient (Q : single_map_equivalence_data a) (i : equivariant_morphism_structure a b) :
    ∃ Q' : single_map_equivalence_data b, ∀ v, Q'.F v = i.to_module_map (Q.F v) :=
  ⟨⟨fun v => i.to_module_map (Q.F v), fun g d hd => by rw [← i.morphism_equivariance, Q.module_map_equiv g d hd],
    fun c d hc => congrArg i.to_module_map (Q.f_map_smul c d hc), (preserves_valuation _ _ _).trans Q.mean,
    (preserves_inner_product _ _ _ _).trans Q.inner_product_zero, by simp only [equivariant_morphism_structure.to_module_map, ← map_preserves_addition_matroid_filtration_valuation, Q.f_add_indep_swap]⟩, fun _ => rfl⟩
theorem exists_extension_with_vanishing_condition {v : finsupp_zmod_p p} {ψ : witt_vector_height_bounds p} (boolean_component_weight : dual_eval_map p 1 v = 0) (hψ : is_nonzero_vanishing_eventually p ψ)
    (h : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v ∧ twist_by_subgroup_element g (dual_eval_map p 0) = ψ ∧ twist_by_subgroup_element g (dual_eval_map p 1) = dual_eval_map p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : dual_eval_map p 1 u = 1 := by
    rw [map_sub, map_smul, boolean_component_weight, _root_.smul_zero, sub_zero]
    simp [e, dual_eval_map]
  have h₀ : ψ u = 0 := by simp [u, h]
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![v, u] ![ψ, dual_eval_map p 1]
    (Fin.forall_fin_two.2 ⟨hψ, basis_vector_is_finite_support 1⟩) (by simp [Fin.forall_fin_two, h, h₀, h₁, boolean_component_weight])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
theorem vanishing_implies_congruence_condition (X : full_equivalence_data a) {z : M.F}
    (hz : ∀ g, twist_by_subgroup_element g (dual_eval_map p 1) = dual_eval_map p 1 → a.to_module_map g z = z)
    (h : X.pairwise_condition_abbreviation 0 z) {v ψ} (boolean_component_weight : dual_eval_map p 1 v = 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h' : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    exists_extension_with_vanishing_condition boolean_component_weight (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.h_map_smul _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.module_map_equiv g _ (basis_ne_zero_x 0),
    ← X.module_map_eq g _ (basis_vector_is_finite_support 0), ← hz g hg]
  exact (preserves_relation_matroid_filtration_valuation_3 (a.hom g) (a.is_pow_of_succ g Unit)).2 h
theorem comp_action_fixes_generator (Q : single_map_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (hg : twist_by_subgroup_element g (dual_eval_map p 1) = dual_eval_map p 1) :
    (a.comp (delta_i p)).to_module_map g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [group_action_on_matroid.comp_coe_x, Q.module_map_equiv _ _ (basis_ne_zero_x 1), ← inverse_of_pairing_basis, galois_action_compat_phi g (basis_vector_is_finite_support 1), hg]

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
