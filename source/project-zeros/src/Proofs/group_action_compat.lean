module

public import Proofs.witt_vector_decomposition
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.normed_cone_structure
public import Proofs.finitely_generated_submodule
public import Proofs.zmod_embedding_constructions
public import Proofs.matroid_filtration_valuation
public import Proofs.step_function_symmetry

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace point_action_compatibility

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem frobenius_map_smul (g : transfer_structure_congruence p m) (c : witt_vector_over_Zp p) (v : witt_vector_finsupp p) : witt_vector_group_action g (c • v) = c • witt_vector_group_action g v := by
  unfold witt_vector_group_action
  rw [Finsupp.sum_smul_index (h := fun l x => x • finsupp_zmod_to_witt_vector_map (g.1 (single_finsupp_probabilistic_independence_bounds l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem action_fixes_power_of_zero (g : transfer_structure_congruence p m) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (k : ℕ) : cyclic_permutation g (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k) = span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k := by
  rw [g_fixes_shifted_a, hg]

theorem action_fixes_special_element (g : transfer_structure_congruence p m) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) : cyclic_permutation g (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)) = q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0) := by
  rw [q0_pow_2b_minus_1, map_span_eq_span_image, Set.image_singleton, hg]

theorem action_preserves_group_action_compatibility {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hh : cyclic_permutation g (hyp 1 0) = hyp 1 0) {N : cost_structure p m}
    (h : condition_at_index 1 0 N) : condition_at_index 1 0 (cyclic_permutation g N) := by
  have quotient_shifted_product := h.cyclic_permutation g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← map_hyp_mul, hh]
  unfold condition_at_index at quotient_shifted_product ⊢
  rw [hyp_eq] at quotient_shifted_product
  simp only [probabilistic_independence_bounds.no_bad_pair_up_to_r, mul_one, hg] at quotient_shifted_product
  exact quotient_shifted_product

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem action_compatibility_with_homomorphism (g : transfer_structure_congruence p m) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (x : Ω.F) :
    transported_element h (X.a g • x) = transported_element ((X.act.hom_is_group_hom g).comp h) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem action_preserves_over_set {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hh : cyclic_permutation g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | condition_at_index 1 0 N} y) : X.Over {N | condition_at_index 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [action_compatibility_with_homomorphism]
  refine hy M _ _ n fun N hN => ?_
  rw [← action_compatibility_with_homomorphism, X.zeta_mul_action g (condition_at_index.implies_module_map_teichmuller_5 hN)]
  exact hn _ (action_preserves_group_action_compatibility hg hh hN)

end point_action_compatibility

open point_action_compatibility in
theorem point_action_compatibility_holds : point_action_compatibility := by
  intro p _ m Ω κ X O g v j y boolean_component_weight hg hh hy
  obtain ⟨line_condition, law⟩ := hy
  refine ⟨action_preserves_over_set hg hh line_condition, ?_⟩
  have off : ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, boolean_component_weight, _root_.smul_zero]
  have zeta_eval_triple := X.zeta_mul_action g (.inl (is_fg_module_map_teichmuller_3 (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j)))
  have node_field_element := X.zeta_mul_action g (.inl (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)))
  rw [action_fixes_power_of_zero g hg] at zeta_eval_triple
  rw [action_fixes_special_element g hg] at node_field_element
  rw [← frobenius_map_smul, ← O.move g _ off hg hh, ← zeta_eval_triple, ← node_field_element, ← val_preserving_equiv_subgroup.smul_dist_add, ← val_preserving_equiv_subgroup.smul_dist_add, ← val_preserving_equiv_subgroup.smul_dist_add, law]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
