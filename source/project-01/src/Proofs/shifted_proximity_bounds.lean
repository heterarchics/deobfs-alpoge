module

public import Proofs.onepoint_embedding_gl2
public import Proofs.projective_line_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform

section effective_bounded_finiteness
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_squared_triangle_inequality_one_point_action_gl_transform (d : finite_strict_complete_distance.submodule_morphism M N) (x y : M.F) :
    dist (d.to_module_map (x ⊞₂ y)) (d.to_module_map x ⊞₂ d.to_module_map y) ^ 2 ≤ 2 * (inner_product_def (d.to_module_map x) (d.to_module_map y) - inner_product_def x y) := by
  have self (u v : M.F) : inner_product_def (u ⊞₂ v) u = hermitian_norm u ^ 2 + inner_product_def u v := by
    rw [inner_product_def, dist_comm, dist_self_add_eq_norm, norm_add_sq_2]; ring
  have h₁ := distance_increases_under_map_probabilistic_independence_bounds d (x ⊞₂ y) x
  have h₂ := distance_increases_under_map_probabilistic_independence_bounds d (x ⊞₂ y) y
  have h₃ := inner_add_le_right (d.to_module_map (x ⊞₂ y)) (d.to_module_map x) (d.to_module_map y)
  rw [self] at h₁
  rw [add2_comm x, self, add2_comm y, dist_symm_normed_cone_structure y] at h₂
  rw [dist_sq_formula_geodesic_square_embedding, norm_add_sq_2, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, norm_add_sq_2]
  linarith
variable (c : pair_with_step_bound M) {x x' : M.F} (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x) (hx' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x') (y : M.F)
include hx
theorem dist_shifted_le_dist : inner_product_def y x ≤ inner_product_def (c.map_gen_x.to_module_map y) x := by
  simpa only [stabilizer_fixes_point c hx] using distance_increases_under_map_probabilistic_independence_bounds c.map_gen_x y x
include hx'
theorem dist_shifted_decreases : codimension_irreducible_component_dimension_3 x x' (c.map_gen_x.to_module_map y) ≤ codimension_irreducible_component_dimension_3 x x' y := by
  rw [codimension_irreducible_component_dimension_3, codimension_irreducible_component_dimension_3]; linarith [dist_shifted_le_dist c hx y, dist_shifted_le_dist c hx' y]
omit hx in
theorem dist_shifted_triangle_bound (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : inner_product_def (c.map_gen_x.to_module_map y) x ≤ inner_product_def y x + codimension_irreducible_component_dimension_3 x x' y := by
  rw [codimension_irreducible_component_dimension_3]; linarith [dist_shifted_le_dist c hx' y, H_dominates_image.mirror_inner_product_nonpos (c.map_gen_x.to_module_map y)]
end effective_bounded_finiteness

structure good_configuration_one_point_action_gl_transform (X : full_equivalence_data a) (c : pair_with_step_bound M) : Prop where
  inv : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z = c.z ∧ a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z' = c.z'
  lift_preserves : ∀ i ≤ 1, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.f i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.h i)
namespace good_configuration_one_point_action_gl_transform
variable {X : full_equivalence_data a} {c : pair_with_step_bound M} (h : good_configuration_one_point_action_gl_transform X c) {η : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem action_commutes_with_shift_proximity_variance_distance_bounds (g : eventually_basis_fixing_subgroup p) (y : M.F) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (c.map_gen_x.to_module_map y) = c.map_gen_x.to_module_map (a.to_module_map (reindex_hom_x p nat_succ_embedding g) y) :=
  transfer_commutes_with_action c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem proximity_extends_to_two (i : ℕ) (hi : i ≤ 2) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.f i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.lift_preserves i (by omega)
  have swap : reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 1) = swap_as_eventually_basis_fixing_element p 1 2 := reindex_hom_maps_generator nat_succ_embedding 0 1
  obtain ⟨hz, hz'⟩ := h.inv (swap_as_eventually_basis_fixing_element p 0 1)
  have hf := swap_action_on_f X 1 2 1
  have hh := swap_action_on_h X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(isometry_preserves_ternary_relation_iff _ _).2 (h.lift_preserves 1 le_rfl).1, (isometry_preserves_ternary_relation_iff _ _).2 (h.lift_preserves 1 le_rfl).2⟩
theorem eval_with_bound (i : ℕ) (hi : i ≤ 2) : codimension_irreducible_component_dimension_3 (X.f i) (X.h i) (c.map_gen_x.to_module_map Φ.H₀) ≤ η :=
  (dist_shifted_decreases c (h.proximity_extends_to_two i hi).1 (h.proximity_extends_to_two i hi).2 _).trans (Φ.eval_with_bound i hi)
theorem quadratic_sum_bound : |inner_product_def (c.map_gen_x.to_module_map Φ.H₀) (X.f 0) + inner_product_def (c.map_gen_x.to_module_map Φ.H₀) (X.f 1) - (p + 1) * hermitian_norm (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.lift_preserves 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.lift_preserves 1 le_rfl
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f 1) (X.h 1) := X.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.h_bound_10
  rw [abs_le]
  constructor <;> linarith [dist_shifted_le_dist c f₀ Φ.H₀, dist_shifted_le_dist c f₁ Φ.H₀, dist_shifted_triangle_bound c h₀ Φ.H₀ X.H_dominates_image,
    dist_shifted_triangle_bound c h₁ Φ.H₀ H_dominates_image, Φ.eval_with_bound 0 (by omega), Φ.eval_with_bound 1 (by omega)]
omit h in
theorem H_value_bounds (s) : codimension_irreducible_component_dimension_3 (X.f 0) (X.h 0) (Φ.H (one_point_to_finsupp s)) ≤ η ∧ hermitian_norm (Φ.H (one_point_to_finsupp s)) ≤ hermitian_norm X.compose_with_map + η := by
  obtain ⟨g, hg⟩ := exists_gl_mapping_infinity_to_onepoint s
  rw [← hg, ← Φ.module_map_eq g _ (basis_ne_zero_x 0)]
  refine ⟨?_, by rw [group_action_on_matroid.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_2]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← action_fixes_f_zero X g, ← action_fixes_h_zero X g]
  simpa only [codimension_irreducible_component_dimension_3, group_action_on_matroid.to_module_map, preserves_distance_matroid_filtration_valuation] using Φ.eval_with_bound 0 (by omega)
theorem convex_combination_dist_bound_proximity_variance_distance_bounds {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0)) (c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.lift_preserves 0 zero_le_one
  have box := dist_squared_triangle_inequality_one_point_action_gl_transform c.map_gen_x (Φ.H (one_point_to_finsupp s)) (t • X.h 0)
  have sum_val_inf := dist_shifted_triangle_bound c f₀ (Φ.H (one_point_to_finsupp s)) ((add2_comm _ _).trans X.H_dominates_image)
  have value_lower_bound := (H_value_bounds Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [d_map_smul, stabilizer_fixes_point c h₀, bregman_smul_right, bregman_smul_right] at box
  rw [codimension_irreducible_component_dimension_3] at sum_val_inf value_lower_bound
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem half_module (hM : M.top_val = 1) : (p ^ 2 + p + 1) * (X.root_element - p * hermitian_norm (X.f 0) ^ 2) ≤
    norm_at_infty (fun s => c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (hermitian_norm X.compose_with_map + η + hermitian_norm (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.half_module
  set T := norm_at_infty fun s => Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0
  set T' := norm_at_infty fun s => c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s)) ⊞₂ t • X.h 0
  have of_target : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (monotone_under_map_probabilistic_independence_bounds hM c.map_gen_x _).trans ((product_norm_lipschitz _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.convex_combination_dist_bound_proximity_variance_distance_bounds Φ ht s).trans_eq (sum_const_onePoint_zmod_p _)
  have label (s) : hermitian_norm (Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0) ≤ hermitian_norm X.compose_with_map + η + hermitian_norm (X.f 0) := by
    have := shift_isometry (Φ.H (one_point_to_finsupp s)) (t • X.h 0) 0 0
    rw [infop_zero_right, ← hermitian_norm, ← hermitian_norm, ← hermitian_norm, gauss_valuation_smul, X.h_phi_norm_eq_f_zero (dual_basis_finite_support 0)] at this
    linarith [(H_value_bounds Φ s).2, mul_le_of_le_one_left (sup_det_nonneg (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (hermitian_norm X.compose_with_map + η + hermitian_norm (X.f 0)) :=
    (product_norm_subadditive _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (sum_const_onePoint_zmod_p _))
  have hT : 0 ≤ T := sup_det_nonneg _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left of_target hT, sq_nonneg (T - T')]
end good_configuration_one_point_action_gl_transform

theorem homomorphism_preserves_dist_ineq (c : pair_with_step_bound M) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) {n n' : N.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (finite_strict_complete_distance.cone_maps_to_cone φ hφ x)) (y : M.F) :
    inner_product_def (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) n ≤ inner_product_def (finite_strict_complete_distance.cone_maps_to_cone φ hφ (c.map_gen_x.to_module_map y)) n := by
  obtain ⟨c', hz, hz'⟩ := exists_transfer_cohomology_class c φ hφ
  rw [transfer_commutes_with_action c φ hφ c' hz hz']
  exact dist_shifted_le_dist c' (symmetric_relation_transfer c'.H_dominates_image hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem continuous_vanishes_near_zero {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
