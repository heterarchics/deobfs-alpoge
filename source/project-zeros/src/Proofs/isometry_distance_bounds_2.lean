module

public import Proofs.shear_matrix_equidistribution
public import Proofs.approximation_transfer_2
public import Proofs.tower_transform_y_functional
public import Proofs.normed_cone_structure
public import Proofs.geodesic_convex_geometry
public import Proofs.equidistribution_relabeling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace isometry_and_injectivity

theorem group_action_isometry_norm_group_action_properties (g : equiv_relabeling_as_monodromy_matrix) (x y : w.A.M.F) : dist (g • x) (g • y) = dist x y := by
  have hn : ∀ z : w.A.M.F, norm_from_origin (g • z) ^ 2 = norm_from_origin z ^ 2 := fun z => by
    rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, smul_preserves_distance]
  have hsq : dist (g • x) (g • y) ^ 2 = dist x y ^ 2 := by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, hn, hn, smul_preserves_distance]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem distance_independence_isometry_and_injectivity {Γ : Type} [Fintype Γ] (y y' : approximation_data_field_sieve_construction w Γ) (X X' : product_finite_type → Γ) (hX : uniform_random_variable X) (hX' : uniform_random_variable X') :
    dist (y.Y X) (y'.Y X) = dist (y.Y X') (y'.Y X') := by
  obtain ⟨g, hg⟩ := iterated_step.equimeasurable_implies_relabeling hX hX'
  rw [← hg, ← y.eqv g X hX, ← y'.eqv g X hX, group_action_isometry_norm_group_action_properties]

theorem bundle_section_ext {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

theorem scalar_two_half_cancel (x : w.A.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

end isometry_and_injectivity

open isometry_and_injectivity in
theorem add_approx_triangle_ineq {Θ Φ : Type} [Fintype Θ] [Fintype Φ] {y₁ y₂ tensor_compat_var y₂' : approximation_data_field_sieve_construction w (Θ × Φ)} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (h₁ : corner_distance_structure (single_step 1 Prod.fst Prod.snd y₁) tensor_compat_var ε)
    (h₂ : corner_distance_structure (single_step 1 Prod.fst Prod.snd y₂) y₂' ε) {Y : product_finite_type → Θ × Φ} (hY : uniform_random_variable Y)
    (hd : dist (y₁.Y Y) (y₂.Y Y) ^ 2 ≤ dist (tensor_compat_var.Y Y) (y₂'.Y Y) ^ 2 + s) :
    dist ((single_step 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y) ((add tensor_compat_var y₂').Y Y) ^ 2 ≤
      s + 4 * ε * √(dist (tensor_compat_var.Y Y) (y₂'.Y Y) ^ 2 + s) + 4 * ε ^ 2 := by
  set D := dist (y₁.Y Y) (y₂.Y Y) with hD
  set D' := dist (tensor_compat_var.Y Y) (y₂'.Y Y) with hD'
  set m : approximation_data_field_sieve_construction w (Θ × Φ) := (add y₁ y₂).smul (1 / 2) with hm
  have hmid : ∀ X : product_finite_type → Θ × Φ, m.Y X = entropy_decomposition_determinant.katet_metric_space.mid (y₁.Y X) (y₂.Y X) := fun X => by
    rw [normed_smul_metric_space.midpoint_eq_half_midpoint_sum]
    rfl
  have h_congruence : corner_distance_structure m y₁ (D / 2) := fun X hX => by
    rw [hmid, dist_comm]
    unfold entropy_decomposition_determinant.katet_metric_space.mid
    rw [entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties.geodesic_distance_property _ _ entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties.half_in_unit_interval_geodesic_square_embedding, distance_independence_isometry_and_injectivity y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  have h_witt_congruence_5 : corner_distance_structure m y₂ (D / 2) := fun X hX => by
    rw [hmid]
    unfold entropy_decomposition_determinant.katet_metric_space.mid
    rw [entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties.geodesic_dist_to_endpoint _ _ entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties.half_in_unit_interval_geodesic_square_embedding, distance_independence_isometry_and_injectivity y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  set p := (single_step 1 Prod.fst Prod.snd m).Y Y with hp
  have ha : dist p (tensor_compat_var.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (corner_distance_structure.single_step 1 Prod.fst Prod.snd h_congruence Y hY) (h₁ Y hY))
  have hb : dist p (y₂'.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (corner_distance_structure.single_step 1 Prod.fst Prod.snd h_witt_congruence_5 Y hY) (h₂ Y hY))
  have derivation_valuation_transfer_from_hypotheses := entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties.midpoint_distance_upper_bound_convex_geometry_busemann (tensor_compat_var.Y Y) (y₂'.Y Y) p
  have hD0 : 0 ≤ D := dist_nonneg
  have hDs : D ≤ √(D' ^ 2 + s) := Real.le_sqrt_of_sq_le hd
  have weighted_monomial_function : m.smul 2 = add y₁ y₂ := bundle_section_ext (funext fun X => scalar_two_half_cancel _)
  have hleft : (single_step 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y = (2 : ℝ≥0) • p := by
    rw [← weighted_monomial_function, hp, ← transform_Y_smul_compat 1 2 (by norm_num) Prod.fst Prod.snd m Y hY, mul_one]
  have hright : (add tensor_compat_var y₂').Y Y = (2 : ℝ≥0) • entropy_decomposition_determinant.katet_metric_space.mid (tensor_compat_var.Y Y) (y₂'.Y Y) := by
    rw [normed_smul_metric_space.midpoint_eq_half_midpoint_sum, scalar_two_half_cancel]
    rfl
  rw [hleft, hright, normed_smul_metric_space.dist_smul_nnreal]
  have ha0 : 0 ≤ dist p (tensor_compat_var.Y Y) := dist_nonneg
  have corollary_Q : 0 ≤ dist p (y₂'.Y Y) := dist_nonneg
  have hsa : dist p (tensor_compat_var.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have quadratic_form_bound_by_rank : dist p (y₂'.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ corollary_Q hb 2
  have hypothesis_5 : ε * D ≤ ε * √(D' ^ 2 + s) := mul_le_mul_of_nonneg_left hDs hε
  push_cast
  nlinarith [derivation_valuation_transfer_from_hypotheses, hsa, quadratic_form_bound_by_rank, hd, hypothesis_5]

end spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps
