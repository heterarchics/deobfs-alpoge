module
public import Proofs.energy_function_decay
public import Proofs.reduction_energy_bound
public import Proofs.submodule_reduction
public import Proofs.subspace_product_swap
public import Proofs.matrix_height_discriminant_bound
public import Proofs.valuation_log_bounds
public import Proofs.distinguished_poly_submodule
public import Proofs.submodule_lattice_operations_2
public import Proofs.resultant_ring_map
public import Proofs.step_infimum_distance_metric
public import Proofs.binary_form_coefficients
public import Proofs.submodule_convolution_bound

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

namespace discriminant_product_coefficient_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def def_discriminant_product_polynomial {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, matrix_step_filtration_foundations.matrix_row_to_poly (parameterized_level_map v) 0 ^ (2 * R v)

theorem discriminant_commutes_with_ring_map_discriminant_product_coefficient_bounds {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (matrix_step_filtration_foundations.matrix_row_to_poly g 0).map φ = matrix_step_filtration_foundations.matrix_row_to_poly (g.map φ) 0 := by
  simp [matrix_step_filtration_foundations.matrix_row_to_poly, Matrix.map_apply]

theorem coefficient_extraction_commutes {k : ℕ} (E : h.matrix_family_structure k) (e e' : ℕ) :
    matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations E.product_degree_multiplicative e e' = toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (def_discriminant_product_polynomial E.parameterized_level_map E.R) e e') := by
  show _ = (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (def_discriminant_product_polynomial E.parameterized_level_map E.R) e e').map (algebraMap (𝓞 L) L)
  rw [matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
  congr 1
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.product_degree_multiplicative, def_discriminant_product_polynomial, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, discriminant_commutes_with_ring_map_discriminant_product_coefficient_bounds]

theorem coeff_map_residue_equals_reduced_coeff {k : ℕ} (E : h.matrix_family_structure k) (q : place_type_measure_minkowski_constructions L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k)
    (hE : E.matrix_family_local_compat q E') (e e' : ℕ) :
    (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (def_discriminant_product_polynomial E.parameterized_level_map E.R) e e').map q.1.ι = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations E'.product_degree_multiplicative e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
  congr 1
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.product_degree_multiplicative, def_discriminant_product_polynomial, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, discriminant_commutes_with_ring_map_discriminant_product_coefficient_bounds]

theorem integer_matrix_toF_to_L_equals_scalar_mult {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (tocomputable_with_exp_bound t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = matrix_map_int_to_ring L t := by
  ext i j
  simp [toF, tocomputable_with_exp_bound, matrix_map_int_to_ring]

theorem integer_matrix_map_prime_ring_equals_scalar_mult {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (tocomputable_with_exp_bound t : Matrix κ' κ (𝓞 L)).map ι = matrix_map_int_to_ring (algebraic_closure_zmod P) t := by
  ext i j
  simp [tocomputable_with_exp_bound, matrix_map_int_to_ring]

theorem reduction_preserves_submodule_bound {k : ℕ} (E : h.matrix_family_structure k) (q : place_type_measure_minkowski_constructions L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k)
    (hE : E.matrix_family_local_compat q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => E.step_infimum_submodule e) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => E'.step_infimum_submodule e := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_eq_inf_comap, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_eq_inf_comap]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.step_infimum_submodule e).preimage_2 (ite_choice L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.step_infimum_submodule e).preimage_2 (ite_choice L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (ite_choice L fun i : Fin e => (i, j)) = toF (ite_choice (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, diagonal_matrix_map]
  rw [h2] at h1
  refine h1.trans (((h.res q).red_commut_with_map _ _).trans ?_)
  rw [diagonal_matrix_map]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (h.reduction_degree_bound E q E' hE e)

theorem field_element_membership {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) : h.W.sub_module_closure_inductive (E.step_infimum_submodule e) := by
  unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.step_infimum_submodule
  exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem relative_bound_via_finite_condition {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) (he : e ≤ 2 * E.total_rank_sum) (q : place_type_measure_minkowski_constructions L)
    (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k) (hE : E.matrix_family_local_compat q E')
    (hfin : (h.block_diagonal_matrix_house_bound_infrastructure q).delta_i (tocomputable_with_exp_bound (sieve_approximation_bounds.integral_scaling_preserves_relation e (e + 2 * E.total_rank_sum)) : Matrix _ _ (𝓞 L))
      (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e + 2 * E.total_rank_sum - e + 1) => E.step_infimum_submodule e) ≠ ∞) :
    valued_lattice.rel ((h.res q).red (E.full_convolution_bound e e)) (E'.full_convolution_bound e e) ≤
      ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i (tocomputable_with_exp_bound (sieve_approximation_bounds.integral_scaling_preserves_relation e (e + 2 * E.total_rank_sum)) : Matrix _ _ (𝓞 L))
        (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e + 2 * E.total_rank_sum - e + 1) => E.step_infimum_submodule e)).toReal := by
  have h_matrix_eq : E'.total_rank_sum = E.total_rank_sum := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.total_rank_sum + 1) = e := by omega
  have hF : E.full_convolution_bound e e = (E.shifted_supremum_submodule e (e + 2 * E.total_rank_sum)).preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations E.product_degree_multiplicative e (e + 2 * E.total_rank_sum)) := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.full_convolution_bound
    rw [hm]
  have hF' : E'.full_convolution_bound e e = (E'.shifted_supremum_submodule e (e + 2 * E.total_rank_sum)).preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations E'.product_degree_multiplicative e (e + 2 * E.total_rank_sum)) := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.full_convolution_bound
    rw [h_matrix_eq, hm]
  have left_kernel_of_one_minus_eps : E.shifted_supremum_submodule e (e + 2 * E.total_rank_sum) = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e + 2 * E.total_rank_sum - e + 1) => E.step_infimum_submodule e).map
      (toF (tocomputable_with_exp_bound (sieve_approximation_bounds.integral_scaling_preserves_relation e (e + 2 * E.total_rank_sum)) : Matrix _ _ (𝓞 L))) := by
    rw [sieve_approximation_bounds.distinguished_poly_decomposition, integer_matrix_toF_to_L_equals_scalar_mult]
  have s1 : (h.res q).red (E.full_convolution_bound e e) ≤
      ((h.res q).red (E.shifted_supremum_submodule e (e + 2 * E.total_rank_sum))).preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations E'.product_degree_multiplicative e (e + 2 * E.total_rank_sum)) := by
    rw [hF, coefficient_extraction_commutes, ← coeff_map_residue_equals_reduced_coeff h E q E' hE]
    exact (h.res q).red_commut_with_map _ _
  have s2 : valued_lattice.rel ((h.res q).red (E.full_convolution_bound e e)) (E'.full_convolution_bound e e) ≤
      valued_lattice.rel ((h.res q).red (E.shifted_supremum_submodule e (e + 2 * E.total_rank_sum))) (E'.shifted_supremum_submodule e (e + 2 * E.total_rank_sum)) := by
    rw [hF']
    refine (valued_lattice.rel_monotone_left s1 _).trans ?_
    have := distance_structure_entropy_decomposition_determinant.rel_monotone_under_map _ (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations E'.product_degree_multiplicative e (e + 2 * E.total_rank_sum))
      ((h.res q).red (E.shifted_supremum_submodule e (e + 2 * E.total_rank_sum))) (E'.shifted_supremum_submodule e (e + 2 * E.total_rank_sum))
    rw [← finite_strict_complete_distance.rel_toReal_eq_rel, ← finite_strict_complete_distance.rel_toReal_eq_rel]
    exact ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) this
  have main_theorem_chain_2_main_implication_chains : ((h.res q).red (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e + 2 * E.total_rank_sum - e + 1) => E.step_infimum_submodule e)).map
      ((tocomputable_with_exp_bound (sieve_approximation_bounds.integral_scaling_preserves_relation e (e + 2 * E.total_rank_sum)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.shifted_supremum_submodule e (e + 2 * E.total_rank_sum) := by
    rw [sieve_approximation_bounds.distinguished_poly_decomposition, integer_matrix_map_prime_ring_equals_scalar_mult]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (reduction_preserves_submodule_bound h E q E' hE e _)
  have main_theorem_chain_3_main_implication_chains := (h.res q).matrix_sub_property_2 (tocomputable_with_exp_bound (sieve_approximation_bounds.integral_scaling_preserves_relation e (e + 2 * E.total_rank_sum)) : Matrix _ _ (𝓞 L))
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e + 2 * E.total_rank_sum - e + 1) => E.step_infimum_submodule e)
  refine s2.trans ((valued_lattice.rel_antitone_right_submodule_relation_properties _ main_theorem_chain_2_main_implication_chains).trans ?_)
  rw [← finite_strict_complete_distance.rel_toReal_eq_rel, left_kernel_of_one_minus_eps]
  exact ENNReal.toReal_mono hfin main_theorem_chain_3_main_implication_chains

end discriminant_product_coefficient_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

open discriminant_product_coefficient_bounds in
theorem exists_uniform_bound_function : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.total_rank_sum →
    ∃ g : place_type_measure_minkowski_constructions L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (place_type_measure_minkowski_constructions L), ∑ q ∈ s, g q * h.normalized_log_norm_field_ext_galois_submodule q ≤ scaled_energy_function h c E 1) ∧
      ∀ (q : place_type_measure_minkowski_constructions L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k), E.matrix_family_local_compat q E' →
        valued_lattice.rel ((h.res q).red (E.full_convolution_bound e e)) (E'.full_convolution_bound e e) ≤ g q := by
  obtain ⟨c, hc, boolean_component_weight⟩ := uniform_constant_existence_discriminant_product_coefficient_bounds h
  refine ⟨c, hc, fun {k} E e he1 e2_intertwining => ?_⟩
  have hX : h.W.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e + 2 * E.total_rank_sum - e + 1) => E.step_infimum_submodule e) :=
    sub_preserves h _ fun _ => field_element_membership h E e
  obtain ⟨hfin, hsum⟩ := prime_sum_bound_by_divisor_function h (tocomputable_with_exp_bound (sieve_approximation_bounds.integral_scaling_preserves_relation e (e + 2 * E.total_rank_sum)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (boolean_component_weight E e he1 e2_intertwining),
    fun q E' hE => relative_bound_via_finite_condition h E e e2_intertwining q E' hE (hfin q)⟩

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds
