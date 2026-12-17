module

public import Proofs.bounded_linear_equivalence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem onepoint_image_card_eq_k : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [Fintype.card_option, ZMod.card])

theorem one_point_zmod_three_distinct (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = OnePoint.infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨OnePoint.infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨OnePoint.infty, (0 : ZMod p), h, h', by simp⟩

theorem group_action_on_matroid.action_isometry_probabilistic_independence_bounds {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (x y : M.F) :
    dist (a.to_module_map g x) (a.to_module_map g y) = dist x y := (linear_map_is_isometry _ _).dist_eq x y

namespace full_equivalence_data
variable {X Y : full_equivalence_data a}
theorem action_decomposition_formula_bounded_linear_combination_extremality_3 (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (s) :
    a.to_module_map g (X.half_sum_def s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (one_point_to_finsupp s)) ⊞₂ X.H (twist_by_subgroup_element g (one_point_embedding s))) := by
  rw [twist_by_subgroup_element, ← X.module_map_equiv g _ (one_point_embedding_nonzero s), ← X.module_map_eq g _ (one_point_pairing_finite_support s)]
  simp only [half_sum_def, group_action_on_matroid.to_module_map, map_preserves_smul, map_preserves_addition_matroid_filtration_valuation]

theorem transitivity_of_action_on_points (s s' : OnePoint (ZMod p)) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ X : full_equivalence_data a, a.to_module_map g (X.half_sum_def s) = X.half_sum_def s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := one_point_zmod_three_distinct s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := one_point_zmod_three_distinct s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := eventually_basis_fixing_subgroup.projective_triple_transitivity h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, boolean_component_weight⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X => by rw [action_decomposition_formula_bounded_linear_combination_extremality_3, half_sum_def, boolean_component_weight, hf, X.f_map_smul r _ hr, X.h_map_smul r' _ hr', hs]⟩

theorem distance_independent_of_point (X Y : full_equivalence_data a) (s s') :
    dist (X.half_sum_def s) (Y.half_sum_def s) = dist (X.half_sum_def s') (Y.half_sum_def s') := by
  obtain ⟨g, hg⟩ := transitivity_of_action_on_points (a := a) s s'
  rw [← hg X, ← hg Y, group_action_on_matroid.action_isometry_probabilistic_independence_bounds]

theorem norm_squared_half_of_f_zero (X : full_equivalence_data a) (s) : p_adic_norm_formula (X.half_sum_def s) ^ 2 = p_adic_norm_formula (X.f 0) ^ 2 / 2 := by
  classical simpa [norm_sq_eq_sq_norm, f_zero_distance] using (reflexive_bounded_linear_combination_extremality X).equivalent_pair_inner_product_formula s s

theorem norm_independent_of_point_bounded_linear_combination_extremality (X : full_equivalence_data a) (s s') : p_adic_norm_formula (X.half_sum_def s) = p_adic_norm_formula (X.half_sum_def s') := by
  rw [← pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero, norm_squared_half_of_f_zero, norm_squared_half_of_f_zero]

theorem all_four_evals_vanish.inner_product_half_of (h : all_four_evals_vanish X Y) (s) : fin_sum_inclusion (X.half_sum_def s) (Y.half_sum_def s) = f_zero_distance X Y / 2 := by
  classical simpa using h.equivalent_pair_inner_product_formula s s

theorem all_four_evals_vanish.midpoint_pairing_vanishes (h : all_four_evals_vanish X Y) (h0 : f_zero_distance X Y = 0) (s t) :
    fin_sum_inclusion (X.half_sum_def s) (Y.half_sum_def t) = 0 := by classical simp [h.equivalent_pair_inner_product_formula s t, h0]

theorem volume_squared_identity (X : full_equivalence_data a) : p_adic_norm_formula X.V ^ 2 = 2 * p_adic_norm_formula (X.f 0) ^ 2 := by
  rw [V, norm_sq_expansion, X.inner_product_zero, X.F_d_equals_f0 (basis_ne_zero_x 1)]; ring

theorem cone_line_eval_V_zero (X : full_equivalence_data a) (s) : fin_sum_inclusion (X.half_sum_def s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := norm_sq_expansion (X.half_sum_def s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.half_convolution_decomposition s).1, X.F_d_equals_f0 (one_point_embedding_nonzero s), norm_squared_half_of_f_zero, norm_smul_nnreal, mul_pow, volume_squared_identity] at h
  push_cast at h; linarith

theorem midpoint_distance_bound_bounded_linear_combination_extremality (X Y : full_equivalence_data a) (s) :
    dist (X.half_sum_def s) (Y.half_sum_def s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← group_action_on_matroid.action_isometry_probabilistic_independence_bounds a (swap_as_eventually_basis_fixing_element p 0 1) (X.f 0), X.module_map_equiv _ _ (basis_ne_zero_x 0), Y.module_map_equiv _ _ (basis_ne_zero_x 0)]
    simp [swap_as_eventually_basis_fixing_element]
  have h := shift_preserves_distance_orthogonal_shift_algebra (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [distance_independent_of_point X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [normed_smul_metric_space.dist_smul_nnreal]; push_cast; linarith

theorem exists_embedding_factorization (ι : ℕ ↪ ℕ) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ (X : full_equivalence_data a) s, (X.lift_zmod_equidistribution_approximation ι).half_sum_def s = a.to_module_map g (X.half_sum_def s) := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![e p (ι 0), e p (ι 1)] ![dual_eval_map p (ι 0), dual_eval_map p (ι 1)]
    (fun i => by fin_cases i <;> exact basis_vector_is_finite_support _)
    fun i j => by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s => ?_⟩
  have boolean_component_weight : g.1 (one_point_to_finsupp s) = lmap_domain_finsupp ι (one_point_to_finsupp s) := by
    cases s using OnePoint.rec <;> simp [one_point_to_finsupp, hg]
  have hf : twist_by_subgroup_element g (one_point_embedding s) = comap_domain_linear ι (one_point_embedding s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (shift_embedding_commute ι 0).symm
    | coe c =>
      change c • twist_by_subgroup_element g (dual_eval_map p 0) - twist_by_subgroup_element g (dual_eval_map p 1) =
        c • comap_domain_linear ι (dual_eval_map p 0) - comap_domain_linear ι (dual_eval_map p 1)
      simp [hg]
  rw [action_decomposition_formula_bounded_linear_combination_extremality_3, boolean_component_weight, hf]; rfl

end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
