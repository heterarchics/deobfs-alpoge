module

public import Proofs.convex_cone_partial_sums

import Proofs.midpoint_distance_identities

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift

open normed_smul_metric_space katet_metric_space

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

section

omit [normed_smul_metric_space X]

private theorem dist_to_midpoint (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (geodesic_distance_property x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem midpoint_coincidence_from_distance_bounds {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := midpoint_distance_upper_bound_convex_geometry_busemann (mid a b) (mid d c) (mid a c); have := midpoint_distance_upper_bound_convex_geometry_busemann a b (mid a c)
  have := midpoint_distance_upper_bound_convex_geometry_busemann d c (mid a c); have := midpoint_distance_upper_bound_convex_geometry_busemann a c a; have := midpoint_distance_upper_bound_convex_geometry_busemann a c c
  have := midpoint_distance_upper_bound_convex_geometry_busemann a c b; have := midpoint_distance_upper_bound_convex_geometry_busemann a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem parallelogram_inequality_with_equal_distances {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := midpoint_coincidence_from_distance_bounds (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [midpoint_comm_x b a, midpoint_comm_x c d]; exact h₀
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : mid b d = mid (mid b a) (mid c d) :=
    midpoint_coincidence_from_distance_bounds (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [midpoint_comm_x b a, midpoint_comm_x c d, ← hac] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h := midpoint_distance_upper_bound_convex_geometry_busemann a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, dist_to_midpoint, h₀, ← hac,
    dist_to_midpoint, ← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, dist_to_midpoint] at h
  nlinarith

end

theorem mid_commutes_with_translation {V u u' : X} (h : fin_sum_inclusion V (u ⊞₂ u') = fin_sum_inclusion V u + fin_sum_inclusion V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := shift_preserves_distance_orthogonal_shift_algebra u V (mid u u') V; have hr := shift_preserves_distance_orthogonal_shift_algebra (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (geodesic_uniqueness (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [dist_invariant_under_additive_map h] <;>
    linarith [dist_to_midpoint u u', midpoint_comm_x u' u ▸ dist_to_midpoint u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem weight_subadditivity_product (x y x' y' : X) :
    fin_sum_inclusion x x' + fin_sum_inclusion x y' + (fin_sum_inclusion y x' + fin_sum_inclusion y y') ≤ fin_sum_inclusion (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [additive_pairing (x ⊞₂ y) x' y', additive_pairing x' x y, additive_pairing y' x y, hermitian_trace_form_symmetric x x', hermitian_trace_form_symmetric y x',
    hermitian_trace_form_symmetric (x ⊞₂ y) x', hermitian_trace_form_symmetric x y', hermitian_trace_form_symmetric y y', hermitian_trace_form_symmetric (x ⊞₂ y) y']

section Prod

variable {𝒦 h_filtration_3 : Set X} (cone_indep_bounds : convex_cone_with_addition 𝒦) (cone_indep_bounds_2 : convex_cone_with_addition h_filtration_3) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_filtration_3, fin_sum_inclusion x y = 0)

include h

theorem norm_additive_on_k_and_w {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_filtration_3) :
    p_adic_norm_formula (x ⊞₂ y) ^ 2 = p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2 := by
  linarith [norm_sq_expansion x y, h x hx y hy]

theorem dist_squared_upper_bound_product {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_3) (hy' : y' ∈ h_filtration_3) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [weight_subadditivity_product x y x' y', h x hx y' hy', hermitian_trace_form_symmetric y x', h x' hx' y hy,
    dist_sq_expansion_normed_cone_structure (x ⊞₂ y) (x' ⊞₂ y'), dist_sq_expansion_normed_cone_structure x x', dist_sq_expansion_normed_cone_structure y y',
    norm_additive_on_k_and_w h hx hy, norm_additive_on_k_and_w h hx' hy']

include cone_indep_bounds_2 in
theorem dist_preserved_under_k_component {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_filtration_3) (hy' : y' ∈ h_filtration_3) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [op_commutativity x y, op_commutativity x y']
  apply dist_invariant_under_additive_map
  rw [h x hx _ (cone_indep_bounds_2.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include cone_indep_bounds cone_indep_bounds_2

theorem dist_squared_exact_product {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_3) (hy' : y' ∈ h_filtration_3) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ h_filtration_3, ∀ u ∈ 𝒦, fin_sum_inclusion v u = 0 := fun v boolean_component_weight u hu => (hermitian_trace_form_symmetric v u).trans (h u hu v boolean_component_weight)
  have hmid : ∀ v ∈ h_filtration_3, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v boolean_component_weight =>
    mid_commutes_with_translation (by rw [ho v boolean_component_weight _ (cone_indep_bounds.box x hx x' hx'), ho v boolean_component_weight x hx, ho v boolean_component_weight x' hx', add_zero])
  have half_r_s_eq : mid x x' ∈ 𝒦 := by rw [midpoint_eq_half_midpoint_sum]; exact cone_indep_bounds.smul _ _ (cone_indep_bounds.box x hx x' hx')
  have hsum :=
    parallelogram_inequality_with_equal_distances (by rw [hmid y hy, hmid y' hy']; exact dist_preserved_under_k_component cone_indep_bounds_2 h half_r_s_eq hy hy')
    (by rw [dist_preserved_under_k_component cone_indep_bounds_2 h hx' hy' hy, dist_comm]) (dist_preserved_under_k_component cone_indep_bounds_2 h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [op_commutativity x, op_commutativity x']; exact dist_preserved_under_k_component cone_indep_bounds ho hy hx hx'] at hsum
  linarith [dist_squared_upper_bound_product h hx hx' hy hy', dist_comm x' x ▸ dist_squared_upper_bound_product h hx' hx hy hy']

theorem weight_additive_on_product {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_3) (hy' : y' ∈ h_filtration_3) :
    fin_sum_inclusion (x ⊞₂ y) (x' ⊞₂ y') = fin_sum_inclusion x x' + fin_sum_inclusion y y' := by
  simp only [fin_sum_inclusion]
  linarith [dist_squared_exact_product cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy', norm_additive_on_k_and_w h hx hy,
    norm_additive_on_k_and_w h hx' hy']

theorem product_operation_commutativity {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_3) (hy' : y' ∈ h_filtration_3) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [norm_sq_expansion (x ⊞₂ y) (x' ⊞₂ y'), norm_additive_on_k_and_w h hx hy,
    norm_additive_on_k_and_w h hx' hy', weight_additive_on_product cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy', norm_sq_expansion x x', norm_sq_expansion y y',
    norm_additive_on_k_and_w h (cone_indep_bounds.box x hx x' hx') (cone_indep_bounds_2.box y hy y' hy'),
    weight_subadditivity_product (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    fin_sum_inclusion.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', hermitian_trace_form_symmetric y x, hermitian_trace_form_symmetric y' x, hermitian_trace_form_symmetric y x', hermitian_trace_form_symmetric y' x',
    hermitian_trace_form_symmetric x' x, hermitian_trace_form_symmetric y' y, weight_subadditivity_product x y x x', weight_subadditivity_product x y y y', weight_subadditivity_product x' y' x x',
    weight_subadditivity_product x' y' y y', norm_sq_eq_sq_norm x, norm_sq_eq_sq_norm y, norm_sq_eq_sq_norm x', norm_sq_eq_sq_norm y']

end Prod

end entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift
