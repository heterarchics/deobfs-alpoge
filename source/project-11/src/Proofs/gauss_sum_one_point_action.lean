module

public import Proofs.good_pair_structure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem three_point_set_card : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem one_point_zmod_three_distinct_elements (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, three_point_set_card]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem group_action_on_matroid.action_isometry_probabilistic_independence_bounds {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (x y : M.F) :
    dist (a.to_module_map g x) (a.to_module_map g y) = dist x y := (linear_map_is_isometry _ _).dist_eq x y

namespace full_equivalence_data
variable {X Y : full_equivalence_data a}
theorem action_decomposition_formula_bounded_linear_combination_extremality_2 (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (s) :
    a.to_module_map g (X.midpoint_def s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (one_point_to_finsupp s)) ⊞₂ X.H (finite_support_shift g (one_point_to_dual s))) := by
  rw [← X.module_map_equiv g _ (one_point_map_nonzero_probabilistic_independence_bounds s), ← X.module_map_eq g _ (bilinear_form_is_unit s), midpoint_def, group_action_on_matroid.to_module_map, isometry_preserves_smul_matroid_filtration_valuation, isometry_preserves_addition_matroid_filtration_valuation]
  rfl
theorem action_transitivity_on_points (s s' : OnePoint (ZMod p)) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ X : full_equivalence_data a, a.to_module_map g (X.midpoint_def s) = X.midpoint_def s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := one_point_zmod_three_distinct_elements s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := one_point_zmod_three_distinct_elements s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := eventually_basis_fixing_subgroup.gl_triple_existence_with_permutation h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [action_decomposition_formula_bounded_linear_combination_extremality_2, e, e', X.F_nnreal_smul r _ hr, X.H_nnreal_smul r' _ hr', hs, midpoint_def]⟩
theorem dist_independent_of_index_bounded_linear_combination_extremality (X Y : full_equivalence_data a) (s s') : dist (X.midpoint_def s) (Y.midpoint_def s) = dist (X.midpoint_def s') (Y.midpoint_def s') := by
  obtain ⟨g, h⟩ := action_transitivity_on_points (a := a) s s'
  rw [← h, ← h, group_action_on_matroid.action_isometry_probabilistic_independence_bounds]
theorem norm_at_s_squared_formula (X : full_equivalence_data a) (s) : norm_from_origin (X.midpoint_def s) ^ 2 = norm_from_origin (X.f 0) ^ 2 / 2 := by
  classical
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2, X.equiv_relation_reflexive.point_subspace_pairing_formula, ite_eq_left rfl, f_zero_distance, inner_self_eq_norm_sq_normed_cone_structure_2]
theorem norm_constant_across_indices (X : full_equivalence_data a) (s s') : norm_from_origin (X.midpoint_def s) = norm_from_origin (X.midpoint_def s') :=
  (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by rw [norm_at_s_squared_formula, norm_at_s_squared_formula])
theorem all_four_evals_vanish.inner_product_halved (h : all_four_evals_vanish X Y) (s) : inner_product_form (X.midpoint_def s) (Y.midpoint_def s) = f_zero_distance X Y / 2 := by
  classical
  rw [h.point_subspace_pairing_formula, ite_eq_left rfl]
theorem all_four_evals_vanish.functional_vanishes_on_flow (h : all_four_evals_vanish X Y) (h0 : f_zero_distance X Y = 0) (s t) : inner_product_form (X.midpoint_def s) (Y.midpoint_def t) = 0 := by
  classical
  rw [h.point_subspace_pairing_formula, h0]
  simp
theorem norm_V_squared_formula (X : full_equivalence_data a) : norm_from_origin X.V ^ 2 = 2 * norm_from_origin (X.f 0) ^ 2 := by
  rw [V, norm_add_sq_x, X.inner_product_zero, X.square_of_F_d (basis_ne_zero_x 1)]
  ring
theorem evaluation_at_half_scale_is_zero (X : full_equivalence_data a) (s) : inner_product_form (X.midpoint_def s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := norm_add_sq_x (X.midpoint_def s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.point_decomposition_via_midpoint s).1, X.square_of_F_d (one_point_map_nonzero_probabilistic_independence_bounds s), norm_at_s_squared_formula, norm_smul_normed_cone_structure, mul_pow, norm_V_squared_formula] at h
  push_cast at h
  linarith
theorem distance_bound_by_average (X Y : full_equivalence_data a) (s) :
    dist (X.midpoint_def s) (Y.midpoint_def s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (swap_as_eventually_basis_fixing_element p 0 1).1 (e p 0) = e p 1 := by simp [swap_as_eventually_basis_fixing_element]
    rw [f, f, ← e, ← X.module_map_equiv _ _ (basis_ne_zero_x 0), ← Y.module_map_equiv _ _ (basis_ne_zero_x 0), group_action_on_matroid.action_isometry_probabilistic_independence_bounds]
  have h₂ := shift_isometry (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_independent_of_index_bounded_linear_combination_extremality X Y s OnePoint.infty, midpoint_def, midpoint_def, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem exists_reindexing_compatibility (ι : ℕ ↪ ℕ) : ∃ g : eventually_basis_fixing_subgroup p, ∀ (X : full_equivalence_data a) s, (X.project_x ι).midpoint_def s = a.to_module_map g (X.midpoint_def s) := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization (p := p) (n := 2) (fun i => e p (ι i)) (fun i => dual_eval_map p (ι i))
    (fun i => dual_basis_finite_support _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have boolean_component_weight : ∀ s, g.1 (one_point_to_finsupp s) = lmap_domain_finsupp ι (one_point_to_finsupp s) := by
    rintro (_ | s)
    · exact h₁.1.trans (embed_shift_commutes ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = lmap_domain_finsupp ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, embed_shift_commutes, embed_shift_commutes]
  have hφ : ∀ s, finite_support_shift g (one_point_to_dual s) = comap_domain_linear ι (one_point_to_dual s) := by
    rintro (_ | s)
    · exact h₀.2.trans (restrict_shift_commutes ι 0).symm
    · change finite_support_shift g (s • dual_eval_map p 0 - dual_eval_map p 1) = comap_domain_linear ι (s • dual_eval_map p 0 - dual_eval_map p 1)
      rw [← restrict_shift_commutes] at h₀ h₁
      rw [finite_support_shift, comap_domain_linear, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [action_decomposition_formula_bounded_linear_combination_extremality_2, boolean_component_weight, hφ]; rfl⟩
end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
