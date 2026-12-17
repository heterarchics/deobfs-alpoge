module
public import Proofs.unipotent_lattice_error
public import Proofs.step_function_subunit
public import Proofs.step_function_matrix_poly
public import Proofs.measure_distance_bounds
public import Proofs.normed_cone_bounds
public import Proofs.bilinear_lipschitz_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem distance_bound_via_integral {k : ℕ} (D : matrix_step_function_data_structure M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : O}
    (hst : s ≠ t) (hP : s - t ∈ 𝔓) (ht : D.bounded_prime_predicate (algebraMap O 𝔽 t, 1)) :
    dist (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set (algebraMap O 𝔽 t, 1)).is_rat_of))
        (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set (algebraMap O 𝔽 s, 1)).is_rat_of)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, B.infimum_def (D.prime_power_vanishing.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : M.lift_sum_formula = 1 := B.sub_unit_trivial
  have hm' : lift_sum_formula (M.Sub Unit) = 1 := B.valuation_subring_from_prime_ideal_valuation_galois_descent.sub_unit_trivial
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have xi_ne_zero : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero xi_ne_zero
  have ht' : (algebraMap O 𝔽 t, (1 : 𝔽)) ≠ 0 := by simp
  have hs' : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp
  have hz : is_step_function_matrix_step_filtration_foundations (trunc_id_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.prime_power_vanishing.box_sum_over_finite_set (algebraMap O 𝔽 t, 1))) (R₀ + 1) :=
    trunc_satisfies_bound (R₀ + 1) _
  have htc := B.sieve_step_inequality D.prime_power_vanishing hst hP hz
  rw [D.equals_sum hs'] at htc
  have differentiability_of_matrix_determinant : (toF (modified_weights t) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [toF, modified_weights, Matrix.det_fin_two]
  have h_lift_preserves_pair : (-(toF (modified_weights t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1, (toF (modified_weights t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) =
      (algebraMap O 𝔽 t, (1 : 𝔽)) := by
    simp [toF, modified_weights]
  have hoff : D.bounded_prime_predicate (-(toF (modified_weights t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1,
      (toF (modified_weights t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) := by rw [h_lift_preserves_pair]; exact ht
  have hct := matrix_step_filtration_foundations.matrix_entry_bound_conjTranspose hm D hk (toF (modified_weights t)) differentiability_of_matrix_determinant hoff (k : ℝ≥0) (by simp) xi_ne_zero _ (R₀ + 1) hz
  dsimp only at hct
  rw [h_lift_preserves_pair, ← D.step_id_on_valid ht] at hct
  have monic_root_height_bound := norm_bounded_by_radius hm D ht'
  have h_c_prime_2 := constant_on_nonzero hm D hs' ht'
  have almost_every := D.bound_at_infinity ht'
  generalize D.prime_power_vanishing.box_sum_over_finite_set (algebraMap O 𝔽 t, 1) = rational_bounded_by at hz htc hct monic_root_height_bound h_c_prime_2 almost_every ⊢
  generalize D.prime_power_vanishing.box_sum_over_finite_set (algebraMap O 𝔽 s, 1) = lattice_reindexing_linear_maps at htc h_c_prime_2 ⊢
  generalize z_def : trunc_id_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • rational_bounded_by) = z at hz htc hct
  generalize eq_i_def : (∫ a, B.infimum_def (D.prime_power_vanishing.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := B.valuation_subring_from_prime_ideal_valuation_galois_descent with boolean_component_weight
  have weight_nonzero : ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm', mul_zero]
  have h_aeval_ne_zero_3 : ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm', mul_zero]
  have hδ : dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) ≤ 1 := by
    rw [← norm_smul_commute kernel_preservation_bounded_height_polynomials_and_eigenform_existence rational_bounded_by, ← z_def]
    exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm' _ _).trans (scaled_element_close hm (by omega) almost_every (D_bounded_by_kR0 D hR))
  have h_delta_nonneg_3 : 0 ≤ dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) := dist_nonneg
  have hr : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) * k = p_adic_norm_formula rational_bounded_by.is_rat_of := by
    rw [norm_smul_nnreal]; push_cast; field_simp
  have hrs : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) = p_adic_norm_formula ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) := by
    rw [norm_smul_nnreal, norm_smul_nnreal, h_c_prime_2]
  have hr0 : 0 ≤ p_adic_norm_formula ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) := norm_nonneg_normed_cone_structure_3 _
  have hrR : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) ≤ R₀ := by
    have h2 : (D.is_real_vector : ℝ) ≤ k * R₀ := by exact_mod_cast D_bounded_by_kR0 D hR
    nlinarith
  generalize h_def_3 : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) = r at hr hrs hr0 hrR
  have cross_product_proportionality : (k : ℝ) * r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) * ((k : ℝ) * r) - I ≤ v.b lattice_reindexing_linear_maps (v.nonunit_iff_valuation_lt_one z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) n = (k : ℝ)⁻¹ * v.b lattice_reindexing_linear_maps n := by
    intro n
    rw [← norm_smul_commute kernel_preservation_bounded_height_polynomials_and_eigenform_existence lattice_reindexing_linear_maps]
    show v.b (((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps).translate_step (-((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps).step_mean)) n = _
    rw [v.b_scales_linearly]
    push_cast
    rfl
  have graded_eigenvector_fixed : r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.nonunit_iff_valuation_lt_one z) := by
    rw [hb]
    have : r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left cross_product_proportionality (inv_nonneg.2 h_k_pos.le)
  have h_val_bound_5 : v.atom_2 (v.nonunit_iff_valuation_lt_one z) = 0 := (v.g_lipschitz_and_bilinear_bound z z).2.1
  have hvt : v.atom_2 (v.nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of)) = 0 := (v.g_lipschitz_and_bilinear_bound ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) 0).2.1
  have hν : dist (v.nonunit_iff_valuation_lt_one z) (v.nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of)) ≤ dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) := by
    have := (v.g_lipschitz_and_bilinear_bound z ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of)).1
    rwa [zero_component_implies_identity_additive_combinatorics_sieve weight_nonzero] at this
  have divisibility : v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.nonunit_iff_valuation_lt_one z) - v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of)) ≤
      r * dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) := by
    have h := b_lipschitz_in_n_additive_combinatorics_sieve v h_aeval_ne_zero_3 h_val_bound_5 hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.nonunit_iff_valuation_lt_one z) - v.b ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) (v.nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of))| :=
          le_abs_self _
      _ ≤ r * dist (v.nonunit_iff_valuation_lt_one z) (v.nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of)) := h
      _ ≤ r * dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) := mul_le_mul_of_nonneg_left hν hr0
  have h_g_dvd_deriv := (v.inner_product_and_distance_inequality ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of) ((k : ℝ≥0)⁻¹ • lattice_reindexing_linear_maps.is_rat_of)).2 _ hvt
  rw [v.dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve weight_nonzero, zero_component_implies_identity_additive_combinatorics_sieve h_aeval_ne_zero_3, hrs, h_def_3] at h_g_dvd_deriv
  have hδr : dist z.is_rat_of ((k : ℝ≥0)⁻¹ • rational_bounded_by.is_rat_of) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [graded_eigenvector_fixed, divisibility, h_g_dvd_deriv, hδr]

end field_bridge_data
end additive_combinatorics_sieve.Field
