module

public import Proofs.norm_radius_bounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem distance_bound_via_integral {k : ℕ} (D : matrix_step_function_data_structure A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : ℤ}
    (hst : s ≠ t) (hP : ((P : ℕ) : ℤ) ∣ s - t) (ht : D.twisted_all_steps_in_complement ((t : ℚ), 1)) :
    dist ((A.pl P).base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair ((t : ℚ), 1)).is_rat_of))
        ((A.pl P).base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair ((s : ℚ), 1)).is_rat_of)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, infimum_def P (D.mk_step_function_data.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : top_val (A.M.Sub Unit) = 1 := probabilistic_independence_bounds.submodule_index_one A
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have xi_ne_zero : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero xi_ne_zero
  have ht' : ((t : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hs' : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hz : is_step_function_matrix_step_filtration_foundations (trunc_id_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.mk_step_function_data.support_pair ((t : ℚ), 1))) (R₀ + 1) := trunc_satisfies_bound (R₀ + 1) _
  have htc := sieve_step_inequality P D.mk_step_function_data hst hP hz
  rw [D.equals_sum hs'] at htc
  have det_bound_divisibility : (foldr_update t).det ≠ 0 := by simp [foldr_update, Matrix.det_fin_two]
  have h_lift_preserves_pair : (-(foldr_update t) 0 1, (foldr_update t) 0 0) = ((t : ℚ), (1 : ℚ)) := by simp [foldr_update]
  have hoff : D.twisted_all_steps_in_complement (-(foldr_update t) 0 1, (foldr_update t) 0 0) := by rw [h_lift_preserves_pair]; exact ht
  have hct := matrix_step_filtration_foundations.product_bound_theta_110 A.mass D hk (foldr_update t) det_bound_divisibility hoff (k : ℝ≥0) (by simp) xi_ne_zero _ (R₀ + 1) hz
  dsimp only at hct
  rw [h_lift_preserves_pair, ← D.step_id_on_valid ht] at hct
  have monic_root_height_bound := norm_bounded_by_radius D ht'
  have h_c_prime := constant_on_nonzero D hs' ht'
  have almost_every := D.bound_at_infinity ht'
  generalize D.mk_step_function_data.support_pair ((t : ℚ), 1) = entropy_height_bounds at hz htc hct monic_root_height_bound h_c_prime almost_every ⊢
  generalize D.mk_step_function_data.support_pair ((s : ℚ), 1) = lattice_reindexing_linear_maps at htc h_c_prime ⊢
  generalize z_def : trunc_id_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • entropy_height_bounds) = z at hz htc hct
  generalize eq_i_def : (∫ a, infimum_def P (D.mk_step_function_data.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := A.pl P with boolean_component_weight
  have weight_nonzero : ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, mul_zero]
  have h_aeval_ne_zero_3 : ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, mul_zero]
  have hδ : dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) ≤ 1 := by
    rw [← norm_smul_commute kernel_preservation_bounded_height_polynomials_and_eigenform_exi entropy_height_bounds, ← z_def]
    exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans (scaled_element_close (by omega) almost_every (D_bounded_by_kR0 D hR))
  have h_delta_nonneg_3 : 0 ≤ dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) := dist_nonneg
  have hr : norm_from_origin ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) * k = norm_from_origin entropy_height_bounds.is_rat_of := by
    rw [norm_smul_nnreal]; push_cast; field_simp
  have hrs : norm_from_origin ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) = norm_from_origin ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) := by
    rw [norm_smul_nnreal, norm_smul_nnreal, h_c_prime]
  have hr0 : 0 ≤ norm_from_origin ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) := norm_nonneg_normed_cone_structure_3 _
  have hrR : norm_from_origin ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) ≤ R₀ := by
    have h2 : (D.total_rank_sum : ℝ) ≤ k * R₀ := by exact_mod_cast D_bounded_by_kR0 D hR
    nlinarith
  generalize h_def_3 : norm_from_origin ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) = r at hr hrs hr0 hrR
  have cross_product_proportionality : (k : ℝ) * r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) * ((k : ℝ) * r) - I ≤ v.b lattice_reindexing_linear_maps (v.base_point z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) n = (k : ℝ)⁻¹ * v.b lattice_reindexing_linear_maps n := by
    intro n
    rw [← norm_smul_commute kernel_preservation_bounded_height_polynomials_and_eigenform_exi lattice_reindexing_linear_maps]
    show v.b (((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps).translate_step (-((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps).step_mean)) n = _
    rw [v.b_scales_linearly]
    push_cast
    rfl
  have graded_eigenvector_fixed : r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.base_point z) := by
    rw [hb]
    have : r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left cross_product_proportionality (inv_nonneg.2 h_k_pos.le)
  have h_val_bound_4 : v.lub_value (v.base_point z) = 0 := (v.g_lipschitz_and_bilinear_bound z z).2.1
  have hvt : v.lub_value (v.base_point ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of)) = 0 := (v.g_lipschitz_and_bilinear_bound ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) 0).2.1
  have hν : dist (v.base_point z) (v.base_point ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of)) ≤ dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) := by
    have := (v.g_lipschitz_and_bilinear_bound z ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of)).1
    rwa [zero_component_implies_identity_additive_combinatorics_sieve weight_nonzero] at this
  have divisibility : v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.base_point z) - v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.base_point ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of)) ≤
      r * dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) := by
    have h := b_lipschitz_in_n_additive_combinatorics_sieve v h_aeval_ne_zero_3 h_val_bound_4 hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.base_point z) - v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.base_point ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of))| :=
          le_abs_self _
      _ ≤ r * dist (v.base_point z) (v.base_point ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of)) := h
      _ ≤ r * dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) := mul_le_mul_of_nonneg_left hν hr0
  have h_g_dvd_deriv := (v.inner_product_and_distance_inequality ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of)).2 _ hvt
  rw [v.dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve weight_nonzero, zero_component_implies_identity_additive_combinatorics_sieve h_aeval_ne_zero_3, hrs, h_def_3] at h_g_dvd_deriv
  have hδr : dist z.is_rat_of ((k : ℝ≥0)⁻¹ • entropy_height_bounds.is_rat_of) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [graded_eigenvector_fixed, divisibility, h_g_dvd_deriv, hδr]

end additive_combinatorics_sieve
