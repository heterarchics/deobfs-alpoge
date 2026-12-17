module

public import Proofs.gauss_sum_one_point_action
public import Proofs.equiv_addition_rearrangement

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X Y Z : full_equivalence_data a}

theorem zero_ne_infinity : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem one_ne_infinity : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem at_zero_is_e0 : one_point_to_finsupp ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem one_point_to_finsupp_at_one_eq_e0_plus_e1 : one_point_to_finsupp ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem one_point_to_dual_at_one_eq_eval0_minus_eval1 : one_point_to_dual ((1 : ZMod p) : OnePoint (ZMod p)) = dual_eval_map p 0 - dual_eval_map p 1 := by
  change (1 : ZMod p) • dual_eval_map p 0 - dual_eval_map p 1 = _
  rw [_root_.one_smul]
theorem bounded_linear_combination_hom_at_zero_eq_h_one (X : full_equivalence_data a) : X.H (one_point_to_dual ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • dual_eval_map p 0 - dual_eval_map p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.H_nnreal_smul _ _ (neg_ne_zero.2 one_ne_zero)]

theorem triple_interpolation {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : eventually_basis_fixing_subgroup p, ∀ X : full_equivalence_data a,
      a.to_module_map g (X.midpoint_def s) = X.midpoint_def s' ∧ a.to_module_map g (X.midpoint_def t) = X.midpoint_def t' ∧ a.to_module_map g (X.midpoint_def u) = X.midpoint_def u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := eventually_basis_fixing_subgroup.gl_triple_existence_with_permutation h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : full_equivalence_data a) c, a.to_module_map g (X.midpoint_def c) = X.midpoint_def (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [action_decomposition_formula_bounded_linear_combination_extremality_2, e, e', X.F_nnreal_smul r _ hr, X.H_nnreal_smul r' _ hr', midpoint_def]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem smul_preserves_sup (g : eventually_basis_fixing_subgroup p) (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem map_preserves_pairing_combined_element_construction (g : eventually_basis_fixing_subgroup p) (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y := preserves_distance_matroid_filtration_valuation _ _ x y

theorem cross_pairing_formula (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : inner_product_form (X.midpoint_def s) (Y.midpoint_def t) = -f_zero_distance X Y / 2 := by
  classical
  rw [h.point_subspace_pairing_formula, ite_eq_right hst]
theorem triple_product_same_index_combined_element_construction (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : sieve_parameter_conditions (Y.midpoint_def s) (Y.midpoint_def t) (X.midpoint_def s) :=
  (Y.point_subspaces_orthogonal hst).mirror_eq_alternate_char.1 (h.eval_s_minus_eval_t hst).1
theorem triple_product_cross_index (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : sieve_parameter_conditions (Y.midpoint_def s) (Y.midpoint_def t) (X.midpoint_def t) :=
  (Y.point_subspaces_orthogonal hst).mirror_eq_alternate_char.1 (h.eval_s_minus_eval_t hst).2
theorem addition_idempotent_law (h : all_four_evals_vanish Z X) {s t} (hst : s ≠ t) : Z.midpoint_def s ⊞₂ X.midpoint_def t ⊞₂ X.midpoint_def s = Z.midpoint_def s :=
  sieve_parameter_conditions.relation_descend (X.point_subspaces_orthogonal hst.symm) (triple_product_same_index_combined_element_construction h hst).symm
theorem pairing_shift_formula (h : all_four_evals_vanish Z X) {s t} (hst : s ≠ t) :
    inner_product_form (Z.midpoint_def s ⊞₂ X.midpoint_def t) (X.midpoint_def s) = (f_zero_distance Z X - f_zero_distance X X) / 2 := by
  rw [dist_symm_normed_cone_structure, sieve_parameter_conditions.inner_add_le_right (X.point_subspaces_orthogonal hst.symm) (triple_product_same_index_combined_element_construction h hst).symm (triple_product_same_index_combined_element_construction X.equiv_relation_reflexive hst).symm,
    cross_pairing_formula X.equiv_relation_reflexive hst, dist_symm_normed_cone_structure, h.inner_product_halved]
  ring

def independent_of_second_index (Z X : full_equivalence_data a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.midpoint_def s ⊞₂ X.midpoint_def t = Z.midpoint_def s ⊞₂ X.midpoint_def u

theorem independent_of_second_index_bound (h : all_four_evals_vanish Z X) {s t u} (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u)
    (hN : -inner_product_form (X.midpoint_def u) (Z.midpoint_def s ⊞₂ X.midpoint_def t) ≤ (f_zero_distance Z X - f_zero_distance X X) / 2) :
    Z.midpoint_def s ⊞₂ X.midpoint_def t = Z.midpoint_def s ⊞₂ X.midpoint_def u := by
  have H_dominates_image := X.point_subspaces_orthogonal transcendence_basis_implies_intermediate_field_generation
  refine H_dominates_image.relation_descend ((H_dominates_image.step_decomposition_iff _).2 (le_antisymm (H_dominates_image.mirror_inner_product_nonpos _) ?_))
    (H_dominates_image.mirror_add (h.eval_s_minus_eval_t transcendence_basis_implies_intermediate_field_generation).1 H_dominates_image.mirror_point_n_prime) ?_
  · rw [pairing_shift_formula h hst, dist_symm_normed_cone_structure]
    linarith
  · rw [addition_idempotent_law h hst, addition_idempotent_law h transcendence_basis_implies_intermediate_field_generation]

theorem independent_of_second_index.global_map (h : independent_of_second_index Z X) : independent_of_second_index Z.global_map X.global_map := by
  obtain ⟨γ, hγ⟩ := gl2_action_on (K := K) (p := p)
  intro s t u hst transcendence_basis_implies_intermediate_field_generation
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne transcendence_basis_implies_intermediate_field_generation)

end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
