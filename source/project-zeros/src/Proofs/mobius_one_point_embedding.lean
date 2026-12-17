module
public import Proofs.zmod_gauss_sum_action
public import Proofs.cotorsion_add_identities
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  {X Y Z : full_equivalence_data a}

theorem zero_point_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) :=
  fun h => zero_ne_one (OnePoint.coe_injective h)
theorem infty_ne_one_point : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
  (OnePoint.coe_ne_infty _).symm
theorem at_zero_is_e0 : one_point_to_finsupp ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [one_point_to_finsupp]
theorem one_point_to_finsupp_at_one_equals_sum : one_point_to_finsupp ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by simp [one_point_to_finsupp]
theorem one_point_embedding_at_one_equals_difference : one_point_embedding ((1 : ZMod p) : OnePoint (ZMod p)) = dual_eval_map p 0 - dual_eval_map p 1 := by
  simp [one_point_embedding]
theorem H_at_zero_eq_h_one (X : full_equivalence_data a) :
    X.H (one_point_embedding ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  simpa [one_point_embedding] using X.h_map_smul (-1) (dual_eval_map p 1) (neg_ne_zero.2 one_ne_zero)
theorem exists_mobius_three_point_mapping {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u)
    (h₃ : t ≠ u) (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : eventually_basis_fixing_subgroup p, ∀ X : full_equivalence_data a,
      a.to_module_map g (X.half_sum_def s) = X.half_sum_def s' ∧ a.to_module_map g (X.half_sum_def t) = X.half_sum_def t' ∧
        a.to_module_map g (X.half_sum_def u) = X.half_sum_def u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, hg⟩ := eventually_basis_fixing_subgroup.projective_triple_transitivity h₁ h₂ h₃ h₁' h₂' h₃'
  have mv : ∀ (X : full_equivalence_data a) c, a.to_module_map g (X.half_sum_def c) = X.half_sum_def (π c) := fun X c => by
    obtain ⟨⟨r, hr, boolean_component_weight⟩, r', hr', hφ⟩ := hg c
    rw [X.action_decomposition_formula_bounded_linear_combination_extremality_3, boolean_component_weight, hφ, X.f_map_smul r _ hr, X.h_map_smul r' _ hr', half_sum_def]
  exact ⟨g, fun X => ⟨by rw [mv, hs], by rw [mv, ht], by rw [mv, hu]⟩⟩
theorem equivariant_map_additive (g : eventually_basis_fixing_subgroup p) (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y :=
  map_preserves_addition_matroid_filtration_valuation _ _ x y
theorem map_preserves_pairing_combined_element_construction (g : eventually_basis_fixing_subgroup p) (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y := preserves_inner_product _ _ x y

theorem bilinear_form_eval_diff_index (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : inner_product_form (X.half_sum_def s) (Y.half_sum_def t) = -f_zero_distance X Y / 2 := by
  classical
  simp [h.equivalent_pair_inner_product_formula, hst]
theorem triple_product_same_index_combined_element_construction (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : valid_params_probabilistic_independence_bounds (Y.half_sum_def s) (Y.half_sum_def t) (X.half_sum_def s) :=
  (Y.distinct_index_orthogonality hst).witness_equivalence_under_condition.1 (h.equivalent_pair_orthogonality_transfer hst).1
theorem triple_product_cross_index (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : valid_params_probabilistic_independence_bounds (Y.half_sum_def s) (Y.half_sum_def t) (X.half_sum_def t) :=
  (Y.distinct_index_orthogonality hst).witness_equivalence_under_condition.1 (h.equivalent_pair_orthogonality_transfer hst).2
theorem binary_op_triple_identity (h : all_four_evals_vanish Z X) {s t} (hst : s ≠ t) :
    Z.half_sum_def s ⊞₂ X.half_sum_def t ⊞₂ X.half_sum_def s = Z.half_sum_def s :=
  valid_params_probabilistic_independence_bounds.of_stab (X.distinct_index_orthogonality hst.symm) (triple_product_cross_index h hst.symm)
theorem cross_ratio_shift_formula (h : all_four_evals_vanish Z X) {s t} (hst : s ≠ t) :
    inner_product_form (Z.half_sum_def s ⊞₂ X.half_sum_def t) (X.half_sum_def s) = (f_zero_distance Z X - f_zero_distance X X) / 2 := by
  rw [inner_symm_normed_cone_structure, valid_params_probabilistic_independence_bounds.additive_pairing (X.distinct_index_orthogonality hst.symm) (triple_product_cross_index h hst.symm)
    (xor_zero_implies_opposite_elements (X.distinct_index_orthogonality hst)).symm, inner_symm_normed_cone_structure (X.half_sum_def s) (Z.half_sum_def s), h.inner_product_half_of,
    bilinear_form_eval_diff_index X.reflexive_bounded_linear_combination_extremality hst]
  ring
def constant_on_slice (Z X : full_equivalence_data a) : Prop :=
  ∀ s t u, s ≠ t → s ≠ u → Z.half_sum_def s ⊞₂ X.half_sum_def t = Z.half_sum_def s ⊞₂ X.half_sum_def u
theorem constant_on_slice_from_inequality (h : all_four_evals_vanish Z X) {s t u} (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u)
    (hN : -inner_product_form (X.half_sum_def u) (Z.half_sum_def s ⊞₂ X.half_sum_def t) ≤ (f_zero_distance Z X - f_zero_distance X X) / 2) :
    Z.half_sum_def s ⊞₂ X.half_sum_def t = Z.half_sum_def s ⊞₂ X.half_sum_def u := by
  have hp : valid_params_probabilistic_independence_bounds (X.half_sum_def s) (X.half_sum_def u) (Z.half_sum_def s ⊞₂ X.half_sum_def t) := show _ + _ = 0 by
    linarith [antipodal_inner_product_nonpos (X.distinct_index_orthogonality transcendence_basis_implies_intermediate_field_generation) (Z.half_sum_def s ⊞₂ X.half_sum_def t), cross_ratio_shift_formula h hst,
      inner_symm_normed_cone_structure (X.half_sum_def u) (Z.half_sum_def s ⊞₂ X.half_sum_def t)]
  rw [← valid_params_probabilistic_independence_bounds.of_stab (X.distinct_index_orthogonality transcendence_basis_implies_intermediate_field_generation) hp, binary_op_triple_identity h hst]
theorem constant_on_slice.global_map (h : constant_on_slice Z X) : constant_on_slice Z.global_map X.global_map := fun s t u hst transcendence_basis_implies_intermediate_field_generation => by
  obtain ⟨γ, hγ⟩ := exists_GL2_element_commutes_with (K := K) (p := p)
  simpa only [hγ] using h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne transcendence_basis_implies_intermediate_field_generation)
end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
