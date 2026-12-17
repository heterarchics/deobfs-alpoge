module

public import Proofs.cone_partial_sum_bounds
import Proofs.midpoint_distance_identities

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift
open normed_smul_metric_space katet_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

private theorem sup_icIci_family : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem midpoint_translation_additivity {V u u' : X} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (geodesic_uniqueness sup_icIci_family ?_ ?_).symm
  · rw [translation_isometry h, ← geodesic_dist_from_start u u' sup_icIci_family]
    exact (shift_isometry u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [translation_isometry h, ← geodesic_dist_to_end u u' sup_icIci_family]
    exact (shift_isometry (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [normed_smul_metric_space X] in
theorem midpoint_coincidence {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine geodesic_uniqueness sup_icIci_family ?_ ?_
  · have := geodesic_convexity_inequality_convex_geometry_busemann_2 a b a c sup_icIci_family
    rw [dist_self, dist_comm b c] at this
    change dist (is_isometric_embedding_convex_comb a b (1 / 2)) (is_isometric_embedding_convex_comb a c (1 / 2)) ≤ _
    linarith
  · have := geodesic_convexity_inequality_convex_geometry_busemann_2 a c d c sup_icIci_family
    rw [dist_self] at this
    change dist (is_isometric_embedding_convex_comb a c (1 / 2)) (is_isometric_embedding_convex_comb d c (1 / 2)) ≤ _
    linarith

omit [normed_smul_metric_space X] in
theorem midpoint_distance_inequality_submodule_projection_idempotent {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := midpoint_coincidence (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have build_step_result : mid b d = mid (mid a b) (mid d c) := by
    rw [midpoint_symmetric_convex_geometry_busemann a b, midpoint_symmetric_convex_geometry_busemann d c] at h₀ ⊢
    exact midpoint_coincidence ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := midpoint_distance_inequality_convex_geometry_busemann a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact geodesic_dist_from_start _ _ sup_icIci_family
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact geodesic_dist_from_start _ _ sup_icIci_family
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← build_step_result]; exact geodesic_dist_from_start _ _ sup_icIci_family
  rw [e₀, e₁, e₂] at cn
  linarith

theorem equiv_addition_expansion (x y x' y' : X) : inner_product_form x x' + inner_product_form x y' + (inner_product_form y x' + inner_product_form y y') ≤ inner_product_form (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := inner_add_le_right (x' ⊞₂ y') x y
  rw [dist_symm_normed_cone_structure _ x, dist_symm_normed_cone_structure _ y, dist_symm_normed_cone_structure _ (x ⊞₂ y)] at h
  linarith [inner_add_le_right x x' y', inner_add_le_right y x' y']

section Prod
variable {𝒦 h_filtration_2 : Set X} (cone_indep_bounds : cone_structure_probabilistic_independence_bounds 𝒦) (cone_indep_bounds_2 : cone_structure_probabilistic_independence_bounds h_filtration_2) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_filtration_2, inner_product_form x y = 0)

include h in
theorem orthogonal_sum_norm_squared {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_filtration_2) : norm_from_origin (x ⊞₂ y) ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 := by
  rw [norm_add_sq_x, h x hx y hy, mul_zero, add_zero]

include h in
theorem dist_sq_subadditivity {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_2) (hy' : y' ∈ h_filtration_2) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := equiv_addition_expansion x y x' y'
  rw [h x hx y' hy', dist_symm_normed_cone_structure y x', h x' hx' y hy] at this
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding x, dist_sq_formula_geodesic_square_embedding y, orthogonal_sum_norm_squared h hx hy, orthogonal_sum_norm_squared h hx' hy']
  linarith

include cone_indep_bounds_2 h in
theorem dist_fiber_isometry {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_filtration_2) (hy' : y' ∈ h_filtration_2) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [add2_comm x, add2_comm x]
  exact translation_isometry (by rw [h x hx _ (cone_indep_bounds_2.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include cone_indep_bounds cone_indep_bounds_2 h
theorem dist_sq_additivity {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_2) (hy' : y' ∈ h_filtration_2) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ h_filtration_2, inner_product_form z (x ⊞₂ x') = inner_product_form z x + inner_product_form z x' := fun z hz => by
    rw [dist_symm_normed_cone_structure z, dist_symm_normed_cone_structure z, dist_symm_normed_cone_structure z, h _ (cone_indep_bounds.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [mid_eq_half_smul_midpoint]; exact cone_indep_bounds.smul _ _ (cone_indep_bounds.box x hx x' hx')
  have low := midpoint_distance_inequality_submodule_projection_idempotent (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [midpoint_translation_additivity (add y hy), midpoint_translation_additivity (add y' hy'), dist_fiber_isometry cone_indep_bounds_2 h mem hy hy'])
    (by rw [dist_fiber_isometry cone_indep_bounds_2 h hx' hy' hy, dist_comm]) (dist_fiber_isometry cone_indep_bounds_2 h hx hy hy')
  rw [translation_isometry (add y hy)] at low
  have up := dist_sq_subadditivity h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [dist_sq_subadditivity h hx hx' hy hy']

theorem inner_product_additivity_submodule_projection_idempotent {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_2) (hy' : y' ∈ h_filtration_2) :
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' := by
  rw [inner_product_form, dist_sq_additivity cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy', orthogonal_sum_norm_squared h hx hy, orthogonal_sum_norm_squared h hx' hy', inner_product_form, inner_product_form]
  ring

theorem product_swap_law {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_2) (hy' : y' ∈ h_filtration_2) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := cone_indep_bounds.box x hx x' hx'
  have h_eval_pair := cone_indep_bounds_2.box y hy y' hy'
  have sq : norm_from_origin ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = norm_from_origin ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [orthogonal_sum_norm_squared h hxx h_eval_pair, norm_add_sq_x, norm_add_sq_x x x', norm_add_sq_x y y', orthogonal_sum_norm_squared h hx hy,
      orthogonal_sum_norm_squared h hx' hy', inner_product_additivity_submodule_projection_idempotent cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy']
    ring
  refine (midpoint_eq_of_diam_bound ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 sq).ge ?_).symm
  rw [sq, inner_product_additivity_submodule_projection_idempotent cone_indep_bounds cone_indep_bounds_2 h hxx hx h_eval_pair hy, inner_product_additivity_submodule_projection_idempotent cone_indep_bounds cone_indep_bounds_2 h hxx hx' h_eval_pair hy', orthogonal_sum_norm_squared h hxx h_eval_pair,
    norm_add_sq_x x x', norm_add_sq_x y y']
  have h₁ := inner_add_le_right x x x'
  have h₂ := inner_add_le_right x' x x'
  have h₃ := inner_add_le_right y y y'
  have h₄ := inner_add_le_right y' y y'
  rw [dist_self_eq_norm_sq, dist_symm_normed_cone_structure _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [dist_symm_normed_cone_structure x x', dist_symm_normed_cone_structure y y']

end Prod

end entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift
