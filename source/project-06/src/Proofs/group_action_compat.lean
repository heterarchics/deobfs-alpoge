import Proofs.witt_vector_point_relation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace point_action_compatibility

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem frobenius_map_smul (g : transfer_structure_congruence p m) (c : witt_vector_over_Zp p) (v : witt_vector_finsupp p) : witt_vector_group_action g (c • v) = c • witt_vector_group_action g v := by
  unfold witt_vector_group_action
  rw [Finsupp.sum_smul_index (h := fun l x => x • witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem action_fixes_power_of_zero (g : transfer_structure_congruence p m) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (k : ℕ) : map_scalar_mult g (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k) = span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k := by
  rw [g_fixes_shifted_a, hg]

theorem action_fixes_special_element (g : transfer_structure_congruence p m) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) : map_scalar_mult g (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)) = to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) := by
  rw [to_subspace_family, map_preserves_span_module_map_teichmuller, Set.image_singleton, hg]

theorem action_preserves_group_action_compatibility {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hh : map_scalar_mult g (hyp 1 0) = hyp 1 0) {N : cost_structure p m}
    (h : condition_at_index 1 0 N) : condition_at_index 1 0 (map_scalar_mult g N) := by
  have indicator_weighted_sum_circuit_complexity_encoding := h.map_scalar_mult g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← map_of_hyp_submodule, hh]
  unfold condition_at_index at indicator_weighted_sum_circuit_complexity_encoding ⊢
  rw [hyp_eq] at indicator_weighted_sum_circuit_complexity_encoding
  simp only [probabilistic_independence_bounds.step_update, mul_one, hg] at indicator_weighted_sum_circuit_complexity_encoding
  exact indicator_weighted_sum_circuit_complexity_encoding

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem action_compatibility_with_homomorphism (g : transfer_structure_congruence p m) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (x : Ω.F) :
    map_field_element h (X.a g • x) = map_field_element ((X.act.hom_is_group_hom g).comp h) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem action_preserves_over_set {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hh : map_scalar_mult g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | condition_at_index 1 0 N} y) : X.Over {N | condition_at_index 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [action_compatibility_with_homomorphism]
  refine hy M _ _ n fun N hN => ?_
  rw [← action_compatibility_with_homomorphism, X.action_on_zeta_equiv g (condition_at_index.implies_module_map_teichmuller_3 hN)]
  exact hn _ (action_preserves_group_action_compatibility hg hh hN)

end point_action_compatibility

open point_action_compatibility in
theorem point_action_compatibility_holds : point_action_compatibility := by
  intro p _ m Ω κ X O g v j y boolean_component_weight hg hh hy
  obtain ⟨line_condition, law⟩ := hy
  refine ⟨action_preserves_over_set hg hh line_condition, ?_⟩
  have off : ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, boolean_component_weight, _root_.smul_zero]
  have zeta_eval_triple := X.action_on_zeta_equiv g (.inl (component_is_fg (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j)))
  have root_in_subfield := X.action_on_zeta_equiv g (.inl (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)))
  rw [action_fixes_power_of_zero g hg] at zeta_eval_triple
  rw [action_fixes_special_element g hg] at root_in_subfield
  rw [← frobenius_map_smul, ← O.move g _ off hg hh, ← zeta_eval_triple, ← root_in_subfield, ← val_preserving_equiv_subgroup.smul_sup_2, ← val_preserving_equiv_subgroup.smul_sup_2, ← val_preserving_equiv_subgroup.smul_sup_2, law]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
