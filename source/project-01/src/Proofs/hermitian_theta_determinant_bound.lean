import Proofs.theta_series_quadratic_forms_2
import Proofs.lattice_congruence_quadratic
import Proofs.theta_lattice_quasi_periodicity
import Proofs.factorial_pi_bound

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.exists_norm_scaling_equality {W : Matrix (Fin g) (Fin g) ℂ} {T : symmetry_data_matrix_quadratic_forms_2 (Fin g)} {κ : ℂ}
    (hT : T.interchange_condition Ω W κ) (h : symmetric_positive_definite_imaginary Ω) (hM : M ≠ 0) (h₂ : Even M) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    ∃ a : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, ‖relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 a)‖ = ‖κ‖ * ‖relation_data_fast_growing_bounds_algebraic W (scaled_y0 b)‖ := by
  have h1 : congruent_mod_lattice_matrix_quadratic_forms_2 2 (scaled_y0 b - main_result_degree_four 2 T.pair_of_fin2) (scaled_y0 b) := congruent_mod_lattice_matrix_quadratic_forms_2.symm ⟨T.pair_of_fin2, sub_sub_cancel _ _⟩
  obtain ⟨l, hl⟩ := congruence_zero_iff_lattice.1 ((h1.relation_even_power_from_two h₂ hM).trans (by simpa using congruence_add_quotient_lift 0 b))
  obtain ⟨l', hl'⟩ := T.sym_inv_2 l
  have h2 : congruent_mod_lattice_matrix_quadratic_forms_2 M (T.map.symm (scaled_y0 b - main_result_degree_four 2 T.pair_of_fin2)) 0 :=
    congruence_zero_iff_lattice.2 ⟨l', by rw [hl, main_result_degree_four, main_result_degree_four, map_smul, hl']⟩
  obtain ⟨a, ha⟩ := h2.congruence_one_map_shift hM
  obtain ⟨η, hη, -, e⟩ := ha.unit_eta_phase_factor theta_quasi_periodicity_holds
  have e' := congrArg norm (e Ω h none)
  rw [theta_at_none_equals_base h.1, theta_at_none_equals_base h.1, norm_mul, hη, one_mul, zero_add] at e'
  refine ⟨a, e'.symm.trans ?_⟩
  rw [hT.2.2, sqrt_eight_lambda_eta, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    exp_norm_eq_one, one_mul]

private theorem imaginary_part_matrix_decomposition (h : symmetric_positive_definite_imaginary Ω) (i : Fin g) : ((matrix_invert_step i Ω).map im).map ofReal =
    gauss_jacobi_update_col i Ω * ((Ω.map im).map ofReal * (gauss_jacobi_update_col i Ω)ᴴ) := by
  have left : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (gauss_jacobi_update_col i Ω * Z) j k =
      if j = i then Z i k / Ω i i else Z j k - Ω j i * Z i k / Ω i i := fun Z j k =>
    inverse_matrix_matvec_entry i Ω (fun l => Z l k) j
  have right : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (Z * (gauss_jacobi_update_col i Ω)ᴴ) j k = if k = i then
      Z j i / starRingEnd ℂ (Ω i i) else Z j k - starRingEnd ℂ (Ω k i) * Z j i / starRingEnd ℂ (Ω i i) :=
    fun Z j k => by
      rw [← conjTranspose_conjTranspose Z, ← conjTranspose_mul, conjTranspose_apply, left]
      split_ifs <;> simp
  have hτ := diagonal_entry_nonzero_matrix_quadratic_forms h i
  have hτ' : starRingEnd ℂ (Ω i i) ≠ 0 := (_root_.map_ne_zero _).2 hτ
  ext j k
  rw [left, right, right]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp only [matrix_invert_step, hj, hk, map_apply, of_apply, im_eq_sub_conj, ite_true, ite_false, map_div₀, map_sub,
      map_mul, map_neg, map_one, h.1.apply i] <;> field_simp <;> ring

private theorem imaginary_part_determinant_formula (h : symmetric_positive_definite_imaginary Ω) (i : Fin g) :
    ((matrix_invert_step i Ω).map im).det = (Ω.map im).det / ‖Ω i i‖ ^ 2 := by
  have cast : ∀ Y : Matrix (Fin g) (Fin g) ℝ, (Y.map ofReal).det = (Y.det : ℂ) := fun Y =>
    (ofRealHom.map_det Y).symm
  have := congrArg det (imaginary_part_matrix_decomposition h i)
  rw [det_mul, det_mul, det_conjTranspose, inverse_matrix_det_formula, cast, cast] at this
  refine ofReal_injective (this.trans ?_)
  rw [ofReal_div, ofReal_pow, ← mul_conj']
  simp only [one_div, star_inv₀, RCLike.star_def]
  ring

private theorem det_imaginary_part_unitary_invariant {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im).det = (Ω.map im).det := by
  have e : ((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im = (U.map ((↑) : ℤ → ℝ))ᵀ * Ω.map im * U.map (↑) := by
    ext j k
    simp [mul_apply, im_sum, re_sum]
  have d : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [e, det_mul, det_mul, det_transpose, d]
  rcases Int.isUnit_iff.1 hU with k | k <;> simp [k]

theorem matrix_reduction_relation.bounded_by_exists_sup {W : Matrix (Fin g) (Fin g) ℂ} (s : matrix_reduction_relation Ω W) (h : symmetric_positive_definite_imaginary Ω) (hM : M ≠ 0) (h₂ : Even M)
    (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : ∃ a : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M,
      ‖relation_data_fast_growing_bounds_algebraic W (scaled_y0 b)‖ ^ 4 * (W.map im).det = ‖relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 a)‖ ^ 4 * (Ω.map im).det := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := hermitian_form_equiv_symm_shift hS
    obtain ⟨a, ha⟩ := (hT Ω h).exists_norm_scaling_equality h hM h₂ b
    have e : (Ω + S.map ((↑) : ℤ → ℂ)).map im = Ω.map im := by
      ext j k
      simp
    exact ⟨a, by rw [ha, e, norm_one, one_mul]⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := hermitian_form_equiv_congruence hU
    obtain ⟨a, ha⟩ := (hT Ω h).exists_norm_scaling_equality h hM h₂ b
    exact ⟨a, by rw [ha, det_imaginary_part_unitary_invariant hU, norm_one, one_mul]⟩
  | invert i =>
    obtain ⟨a, ha⟩ := (automorphic_factor_for_theta h i).exists_norm_scaling_equality h hM h₂ b
    have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖Ω i i‖ ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow, one_div, cpow_ofNat_inv_pow]
      simp
    exact ⟨a, by rw [ha, imaginary_part_determinant_formula h, mul_pow, norm_div, div_pow, h1, norm_one]; ring⟩

theorem hermite_reduction_conditions.det_imaginary_part_lower_bound (h : hermite_reduction_conditions Ω) : (1 / (2 * (g + 1).factorial) : ℝ) ^ g ≤ (Ω.map im).det := by
  have hY := h.symm_implies.2.isHermitian
  rw [hY.det_eq_prod_eigenvalues]
  have key : ∀ i, (1 / (2 * (g + 1).factorial) : ℝ) ≤ hY.eigenvalues i := fun i => by
    have h1 := h.gen_set_at_j (hY.eigenvectorBasis i).ofLp
    have h2 : ∑ j, (hY.eigenvectorBasis i).ofLp j ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hY.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : imaginary_quadratic_form_matrix_quadratic_forms Ω (hY.eigenvectorBasis i).ofLp = hY.eigenvalues i := (hY.eigenvalues_eq i).symm
    rw [h2, h3] at h1
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast h1
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity) fun i _ => key i

theorem sup_norm_det_lower_bound (hM : def_factorial_power_bound g ≤ M) (h₂ : Even M) (h : symmetric_positive_definite_complex_matrix Ω) :
    (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ (⨆ c, ‖theta_series_zero_linear_term M Ω c‖) ^ 4 * (Ω.map im).det := by
  have omega1_relation : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hM).ne'
  obtain ⟨W, hW, c⟩ := exists_scaling_with_height_bound (Ω := Ω) h
  have key : symmetric_positive_definite_imaginary Ω → ∃ a : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M,
      (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ ‖relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 a)‖ ^ 4 * (Ω.map im).det := by
    clear h
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨b, hb⟩ := hW.exists_bounded_evaluation hM
      refine fun _ => ⟨b, mul_le_mul ?_ hW.det_imaginary_part_lower_bound (by positivity) (by positivity)⟩
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 4)
    | head s _ ih =>
      intro k
      obtain ⟨b, hb⟩ := ih (s.symm_implies k)
      obtain ⟨a, ha⟩ := s.bounded_by_exists_sup k omega1_relation h₂ b
      exact ⟨a, ha ▸ hb⟩
  obtain ⟨a, ha⟩ := key h
  have trace_bound_condition : ‖bilinear_form_evaluation_matrix_quadratic_forms a‖ = 1 :=
    norm_eq_one_of_pow_eq_one (root_of_unity_order_bound_matrix_quadratic_forms a) (mul_ne_zero two_ne_zero (pow_ne_zero _ omega1_relation))
  have hle : ‖relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 a)‖ ≤ ⨆ c, ‖theta_series_zero_linear_term M Ω c‖ := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove a)
    rw [twisted_eval_symmetric_case h.1, norm_mul, trace_bound_condition, one_mul]
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 4) h.2.det_pos.le)

end matrix_quadratic_forms_2
