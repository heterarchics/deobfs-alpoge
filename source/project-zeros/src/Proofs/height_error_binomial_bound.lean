module

public import Proofs.sieve_weight_construction
public import Proofs.lipschitz_bilinear_bound
public import Proofs.projection_orth_decomp
public import Proofs.projection_contraction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem height_bound_with_error_binomial_matrix_interpolation_properties (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} (hω : w.tendsto_to_zero_transverse_tendsto ω) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {x : ∀ P : Nat.Primes, (w.A.res P).M.F} {e δ ν : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ)
    (hδ : δ ≤ 1 / 2) (hx : ∀ P ∈ ω.S, norm_from_origin (x P) ≤ ν) : norm_from_origin y ≤ ν + 3 * e + δ := by
  classical
  obtain ⟨g, hg0, independent_on_Z, h_ae_nonsingular⟩ := h
  have hw0 := ω.nonneg
  have he0 : 0 ≤ e :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (hg0 P)) independent_on_Z
  set G := ω.S.filter (fun P => dist (w.residual_map P y) (x P) ≤ g P + δ ∧ 0 < ω.w P) with hG
  have power_ineq_hy1 : 1 / 2 ≤ ∑ P ∈ G, ω.w P := by
    unfold prime_weight_structure.weight_exception_sum_bound at h_ae_nonsingular
    have hsplit := Finset.sum_filter_add_sum_filter_not ω.S
      (fun P => dist (w.residual_map P y) (x P) ≤ g P + δ) ω.w
    have hG' : ∑ P ∈ ω.S.filter (fun P => dist (w.residual_map P y) (x P) ≤ g P + δ), ω.w P =
        ∑ P ∈ G, ω.w P := by
      rw [hG, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases h1 : dist (w.residual_map P y) (x P) ≤ g P + δ
      · by_cases h2 : 0 < ω.w P
        · simp [h1, h2]
        · have h3 : ω.w P = 0 := le_antisymm (not_lt.1 h2) (hw0 P)
          simp [h1, h3]
      · simp [h1]
    have h1 := ω.gaussian_sum_one_dim_bound
    have h4 : ∑ P ∈ ω.S.filter (fun P => ¬ dist (w.residual_map P y) (x P) ≤ g P + δ), ω.w P ≤ δ := by
      convert h_ae_nonsingular using 2
    linarith
  have gz_nonzero : G.Nonempty := Finset.nonempty_of_sum_ne_zero (f := ω.w) (ne_of_gt (by linarith))
  obtain ⟨P, hPG, h_subset_span⟩ := Finset.exists_le_of_sum_le (f := fun P => ω.w P * g P)
    (g := fun P => ω.w P * (2 * e)) gz_nonzero (by
      have hsub : ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hw0 P) (hg0 P)
      have hmul : ∑ P ∈ G, ω.w P * (2 * e) = (∑ P ∈ G, ω.w P) * (2 * e) := Finset.sum_mul _ _ _ |>.symm
      show ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ G, ω.w P * (2 * e)
      rw [hmul]
      nlinarith)
  obtain ⟨h_weighted_homog_sum, hdist, h_ne_zero_3⟩ : P ∈ ω.S ∧ dist (w.residual_map P y) (x P) ≤ g P + δ ∧ 0 < ω.w P := by
    have := Finset.mem_filter.1 hPG
    exact ⟨this.1, this.2.1, this.2.2⟩
  have integer_primitive : g P ≤ 2 * e := le_of_mul_le_mul_left h_subset_span h_ne_zero_3
  have hSp : P ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 h_weighted_homog_sum)
  have threshold_bound_2 : entropy_decomposition_determinant.top_val (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
  have monomial_in_a : entropy_decomposition_determinant.top_val ((w.A.res P).M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact (w.A.res P).mass
  have hyc : norm_from_origin y = norm_from_origin y.is_rat_of := by
    have h1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp threshold_bound_2 y
    rw [hy.mean] at h1
    exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [h1]; ring)
  have hy1 : norm_from_origin y = norm_from_origin (w.residual_map P y).is_rat_of := by
    rw [hyc, w.prime_indexed_map_coincides hSp]
    unfold additive_combinatorics_sieve.Field.masking_structure.field_map
    exact (additive_combinatorics_sieve.Field.field_bridge_data.map_preserves_lipschitz (w.res (w.prime_index_pair P hSp)) y).symm
  have distance_triangle_ineq : norm_from_origin (w.residual_map P y) ≤ norm_from_origin (x P) + dist (w.residual_map P y) (x P) := by
    unfold normed_smul_metric_space.norm_from_origin
    linarith [dist_triangle (w.residual_map P y) (x P) 0]
  calc norm_from_origin y = norm_from_origin (w.residual_map P y).is_rat_of := hy1
    _ ≤ norm_from_origin (w.residual_map P y) := step_function_structure_entropy_decomposition_determinant.le_R monomial_in_a _
    _ ≤ norm_from_origin (x P) + dist (w.residual_map P y) (x P) := distance_triangle_ineq
    _ ≤ ν + (g P + δ) := add_le_add (hx P h_weighted_homog_sum) hdist
    _ ≤ ν + 3 * e + δ := by linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
