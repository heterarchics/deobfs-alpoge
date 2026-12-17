module
public import Proofs.determinant_positivity_identities
public import Proofs.tensor_product_polynomials
public import Proofs.determinant_log_sum
public import Proofs.discriminant_sqrt_bounds
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace spectral_character_approximation.Filter.taylor_expansion_coefficients

open spectral_character_approximation.Filter

theorem taylor_coeff_formula_taylor_expansion_coefficients (t : ℝ) (p : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (taylor t p).coeff k =
      ∑ i ∈ Finset.range (r + 1), ((i.choose k : ℕ) : ℝ) * t ^ (i - k) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply,
    sum_over_range' p (f := fun i a => monomial (i - k) (((i.choose k : ℕ) : ℝ) * a))
      (fun n => by simp) (r + 1) (by omega), eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]
  ring

theorem fin3_integer_or_two (v : Fin 3) : (∃ t : ℤ, Q_to_B v = some t) ∨ v = 2 := by
  fin_cases v
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inl ⟨-2, rfl⟩
  · exact Or.inr rfl

theorem natDegree_le_one_polynomial_degree_bounds_3 (x β : ℝ) : (C x + C β * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

theorem natDegree_le_one_taylor_expansion_coefficients_2 (v : Fin 3) : (linear_poly_sieve_constructions v).natDegree ≤ 1 := by
  rcases fin3_integer_or_two v with ⟨t, h⟩ | rfl
  · simp only [linear_poly_sieve_constructions, h]
    exact natDegree_le_one_polynomial_degree_bounds_3 _ _
  · rw [determinant_and_rescaling_identities.two_factorization]
    exact natDegree_le_one_polynomial_degree_bounds_3 _ _

theorem natDegree_le_one_taylor_expansion_coefficients_3 (v : Fin 3) : (shifted_poly v).natDegree ≤ 1 := by
  rcases fin3_integer_or_two v with ⟨t, h⟩ | rfl
  · simp only [shifted_poly, h]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [determinant_and_rescaling_identities.shifted_poly_at_two_equals_constant, natDegree_C]
    exact zero_le_one

theorem natDegree_le_r (r : ℕ) (v : Fin 3) (l : ℕ) (hl : l ≤ r) :
    (tensor_product_polynomials.Sub_scaled r v l).natDegree ≤ r := by
  unfold tensor_product_polynomials.Sub_scaled
  have h1 := natDegree_pow_le_of_le (r - l) (natDegree_le_one_taylor_expansion_coefficients_2 v)
  have h2 := natDegree_pow_le_of_le l (natDegree_le_one_taylor_expansion_coefficients_3 v)
  have h3 := natDegree_C_mul_le (Real.sqrt ((r.choose l : ℕ) : ℝ)) (linear_poly_sieve_constructions v ^ (r - l))
  have h4 := natDegree_mul_le (p := C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * linear_poly_sieve_constructions v ^ (r - l))
    (q := shifted_poly v ^ l)
  omega

theorem taylor_linear_term {v : Fin 3} {t : ℤ} (h : Q_to_B v = some t) :
    taylor (t : ℝ) (linear_poly_sieve_constructions v) = C (la v) + C ((constant_six_twentyfifths + c_coeff * t) / la v) * X := by
  have hl := determinant_and_rescaling_identities.la_pos v
  have hsq : la v * la v = cross_coefficient_bilinear_form t t := by
    rw [← sq, determinant_and_rescaling_identities.la_squared_eq_times_A, determinant_and_rescaling_identities.diag_equals_times_A h]
  have e : (constant_fourteen_twentyfifths + constant_six_twentyfifths * t) / la v + (constant_six_twentyfifths + c_coeff * t) / la v * t = la v := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hl.ne', hsq]
    simp only [cross_coefficient_bilinear_form]
    ring
  simp only [linear_poly_sieve_constructions, h, map_add, taylor_C, taylor_mul, taylor_X]
  set p := (constant_fourteen_twentyfifths + constant_six_twentyfifths * (t : ℝ)) / la v
  set q := (constant_six_twentyfifths + c_coeff * (t : ℝ)) / la v
  rw [← e, map_add, map_mul]
  ring

theorem taylor_sqrt_det_term {v : Fin 3} {t : ℤ} (h : Q_to_B v = some t) :
    taylor (t : ℝ) (shifted_poly v) = C (Real.sqrt det / la v) * X := by
  simp only [shifted_poly, h, taylor_mul, taylor_C, map_sub, taylor_X]
  ring

theorem taylor_binomial_expansion {v : Fin 3} {t : ℤ} (h : Q_to_B v = some t) (r l : ℕ) :
    taylor (t : ℝ) (tensor_product_polynomials.Sub_scaled r v l) = C (Real.sqrt ((r.choose l : ℕ) : ℝ)) *
      (C (la v) + C ((constant_six_twentyfifths + c_coeff * t) / la v) * X) ^ (r - l) *
        (C (Real.sqrt det / la v) * X) ^ l := by
  rw [tensor_product_polynomials.Sub_scaled, taylor_mul, taylor_mul, taylor_C, taylor_pow, taylor_pow, taylor_linear_term h,
    taylor_sqrt_det_term h]

theorem coeff_product_with_X_power (a x β c : ℝ) (m l k : ℕ) :
    (C a * (C x + C β * X) ^ m * (C c * X) ^ l).coeff k =
      if l ≤ k then (C a * (C x + C β * X) ^ m * C (c ^ l)).coeff (k - l) else 0 := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']

theorem coeff_top_degree_binomial (x β : ℝ) (m : ℕ) : ((C x + C β * X) ^ m).coeff m = β ^ m := by
  have h := coeff_pow_of_natDegree_le (m := m) (natDegree_le_one_polynomial_degree_bounds_3 x β)
  rw [mul_one] at h
  rw [h]
  simp

theorem coeff_above_degree_vanishes (x β : ℝ) (m n : ℕ) (h : m < n) : ((C x + C β * X) ^ m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((natDegree_pow_le_of_le m (natDegree_le_one_polynomial_degree_bounds_3 x β)).trans (mul_one m).le) h)

theorem matrix_entry_equals_taylor_coeff {v : Fin 3} {t : ℤ} (h : Q_to_B v = some t) (r : ℕ) (k l : Fin (r + 1)) :
    (reversal_or_binomial_matrix (R := ℝ) r v * scaled_power_matrix r v) k l = (taylor (t : ℝ) (tensor_product_polynomials.Sub_scaled r v l)).coeff k := by
  rw [taylor_coeff_formula_taylor_expansion_coefficients _ _ r _ (natDegree_le_r r v l (Nat.lt_succ_iff.mp l.isLt))]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ((i.choose k : ℕ) : ℝ) * (t : ℝ) ^ (i - k) *
    (tensor_product_polynomials.Sub_scaled r v l).coeff i) (r + 1))
  simp only [Matrix.mul_apply, reversal_or_binomial_matrix, h, binomial_matrix_sieve_constructions, tensor_product_polynomials.binomial_component_coeff]
  all_goals rfl

theorem matrix_entry_v2_coefficient (r : ℕ) (k l : Fin (r + 1)) :
    (reversal_or_binomial_matrix (R := ℝ) r 2 * scaled_power_matrix r 2) k l = (tensor_product_polynomials.Sub_scaled r 2 l).coeff (r - k) := by
  have h2 : Q_to_B 2 = none := rfl
  rw [Matrix.mul_apply]
  simp only [reversal_or_binomial_matrix, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, tensor_product_polynomials.binomial_component_coeff, Fin.val_rev]
  congr 1
  omega

theorem coeff_explicit (r l n : ℕ) :
    (tensor_product_polynomials.Sub_scaled r 2 l).coeff n = Real.sqrt ((r.choose l : ℕ) : ℝ) *
      ((C (constant_six_twentyfifths / la 2) + C (c_coeff / la 2) * X) ^ (r - l)).coeff n * (Real.sqrt det / la 2) ^ l := by
  rw [tensor_product_polynomials.Sub_scaled, determinant_and_rescaling_identities.two_factorization, determinant_and_rescaling_identities.shifted_poly_at_two_equals_constant, ← C_pow, coeff_mul_C, coeff_C_mul]

theorem over_la2_eq_la2 : c_coeff / la 2 = la 2 := by
  rw [div_eq_iff (determinant_and_rescaling_identities.la_pos 2).ne', ← sq, determinant_and_rescaling_identities.la_squared_eq_times_A, determinant_and_rescaling_identities.weight_sum_equals_aux_times_A]

theorem la_v_lower_bound (v : Fin 3) : (1 / 3 : ℝ) ≤ la v := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), la]
  apply Real.sqrt_le_sqrt
  fin_cases v <;> norm_num [complement_weight, A]

theorem sqrt_det_over_la_lower_bound (v : Fin 3) : (1 / 3 : ℝ) ≤ Real.sqrt det / la v := by
  have hla := determinant_and_rescaling_identities.la_pos v
  rw [le_div_iff₀ hla, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 3 * la v)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, determinant_and_rescaling_identities.la_squared_eq_times_A, determinant_and_rescaling_identities.determinant_equals_four_over_125_determinant_log_sum]
  fin_cases v <;> norm_num [complement_weight, A]

theorem weighted_quadratic_form_identity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    ∑ l, w l * (Mᵀ *ᵥ z) l ^ 2 = z ⬝ᵥ ((M * Matrix.diagonal w * Mᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sum_scaled_quadratic_forms {n : ℕ} (c : Fin 3 → ℝ) (Y : Fin 3 → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ v, c v * (z ⬝ᵥ (Y v *ᵥ z)) = z ⬝ᵥ ((∑ v, c v • Y v) *ᵥ z) := by
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

end spectral_character_approximation.Filter.taylor_expansion_coefficients

namespace spectral_character_approximation.Filter

theorem det_equals_product_A : det = ∏ v, A v := determinant_and_rescaling_identities.det_equals_product_A

theorem diag_equals_times_A {v : Fin 3} {t : ℤ} (h : Q_to_B v = some t) : cross_coefficient_bilinear_form t t = complement_weight v * A v :=
  determinant_and_rescaling_identities.diag_equals_times_A h

theorem weight_sum_equals_aux_times_A : c_coeff = complement_weight 2 * A 2 := determinant_and_rescaling_identities.weight_sum_equals_aux_times_A

theorem la_squared_eq_times_A (v : Fin 3) : la v ^ 2 = complement_weight v * A v := determinant_and_rescaling_identities.la_squared_eq_times_A v

theorem bilinear_form_decomposition_sieve_constructions (v : Fin 3) (σ τ : ℝ) :
    cross_coefficient_bilinear_form σ τ = (linear_poly_sieve_constructions v).eval σ * (linear_poly_sieve_constructions v).eval τ + (shifted_poly v).eval σ * (shifted_poly v).eval τ :=
  determinant_and_rescaling_identities.bilinear_form_decomposition_sieve_constructions v σ τ

theorem sum_eval_equals (σ τ : ℝ) : ∑ v, complement_weight v * ((linear_poly_sieve_constructions v).eval σ * (linear_poly_sieve_constructions v).eval τ) = cross_coefficient_bilinear_form σ τ :=
  determinant_and_rescaling_identities.sum_eval_equals σ τ

theorem matrix_times_transpose_identity (r : ℕ) (v : Fin 3) : scaled_power_matrix r v * (scaled_power_matrix r v)ᵀ = power_matrix_sieve_constructions r :=
  tensor_product_polynomials.matrix_times_transpose_identity r v

theorem weighted_matrix_sum_identity (r : ℕ) :
    ∑ v, complement_weight v • (scaled_power_matrix r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (scaled_power_matrix r v)ᵀ) = (r : ℝ) • power_matrix_sieve_constructions r :=
  tensor_product_polynomials.weighted_matrix_sum_identity r

theorem strict_upper_triangular_vanishes (r : ℕ) (v : Fin 3) {k l : Fin (r + 1)} (h : k < l) :
    (reversal_or_binomial_matrix (R := ℝ) r v * scaled_power_matrix r v) k l = 0 := by
  have exists_compatible_beta : (k : ℕ) < l := h
  have hl := l.isLt
  rcases taylor_expansion_coefficients.fin3_integer_or_two v with ⟨t, ht⟩ | rfl
  · rw [taylor_expansion_coefficients.matrix_entry_equals_taylor_coeff ht, taylor_expansion_coefficients.taylor_binomial_expansion ht, taylor_expansion_coefficients.coeff_product_with_X_power, if_neg (by omega)]
  · rw [taylor_expansion_coefficients.matrix_entry_v2_coefficient, taylor_expansion_coefficients.coeff_explicit, taylor_expansion_coefficients.coeff_above_degree_vanishes _ _ _ _ (by omega),
      mul_zero, zero_mul]

theorem diagonal_entry_equals_sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    (reversal_or_binomial_matrix (R := ℝ) r v * scaled_power_matrix r v) l l = sd r v l := by
  rcases taylor_expansion_coefficients.fin3_integer_or_two v with ⟨t, ht⟩ | rfl
  · rw [taylor_expansion_coefficients.matrix_entry_equals_taylor_coeff ht, taylor_expansion_coefficients.taylor_binomial_expansion ht, taylor_expansion_coefficients.coeff_product_with_X_power, if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, add_zero, sd]
  · rw [taylor_expansion_coefficients.matrix_entry_v2_coefficient, taylor_expansion_coefficients.coeff_explicit, taylor_expansion_coefficients.coeff_top_degree_binomial, taylor_expansion_coefficients.over_la2_eq_la2]
    rfl

theorem sd_lower_bound (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : (1 / 3 : ℝ) ^ r ≤ sd r v l := by
  have hlr : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have h1 : (1 : ℝ) ≤ Real.sqrt ((r.choose l : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.choose_pos hlr
  have h2 := taylor_expansion_coefficients.la_v_lower_bound v
  have h3 := taylor_expansion_coefficients.sqrt_det_over_la_lower_bound v
  have e : (1 / 3 : ℝ) ^ r = 1 * (1 / 3) ^ (r - (l : ℕ)) * (1 / 3) ^ (l : ℕ) := by
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlr]
  rw [e, sd]
  gcongr

theorem matrix_is_invertible (r : ℕ) (v : Fin 3) : IsUnit (scaled_power_matrix r v).det := by
  have hT : (reversal_or_binomial_matrix (R := ℝ) r v * scaled_power_matrix r v).det = ∏ l, sd r v l := by
    rw [Matrix.det_of_isLowerTriangular _
      (by intro i j h; exact strict_upper_triangular_vanishes r v (OrderDual.toDual_lt_toDual.mp h))]
    exact Finset.prod_congr rfl fun l _ => diagonal_entry_equals_sd r v l
  have kernel_nonzero_2 : (reversal_or_binomial_matrix (R := ℝ) r v * scaled_power_matrix r v).det ≠ 0 := by
    rw [hT]
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      (lt_of_lt_of_le (by positivity) (sd_lower_bound r v l)).ne'
  rw [Matrix.det_mul] at kernel_nonzero_2
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul kernel_nonzero_2)

theorem is_invertible (r : ℕ) : IsUnit (power_matrix_sieve_constructions r).det := by
  rw [← tensor_product_polynomials.matrix_times_transpose_identity r 0, Matrix.det_mul, Matrix.det_transpose]
  exact (matrix_is_invertible r 0).mul (matrix_is_invertible r 0)

theorem inverse_via_transpose (r : ℕ) (v : Fin 3) : (scaled_power_matrix r v)⁻¹ = (scaled_power_matrix r v)ᵀ * (power_matrix_sieve_constructions r)⁻¹ := by
  have h1 : (scaled_power_matrix r v)⁻¹ * scaled_power_matrix r v = 1 := Matrix.nonsing_inv_mul _ (matrix_is_invertible r v)
  have h2 : power_matrix_sieve_constructions r * (power_matrix_sieve_constructions r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (is_invertible r)
  calc (scaled_power_matrix r v)⁻¹ = (scaled_power_matrix r v)⁻¹ * (power_matrix_sieve_constructions r * (power_matrix_sieve_constructions r)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((scaled_power_matrix r v)⁻¹ * scaled_power_matrix r v) * (scaled_power_matrix r v)ᵀ * (power_matrix_sieve_constructions r)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc            (scaled_power_matrix r v),
          tensor_product_polynomials.matrix_times_transpose_identity]
    _ = (scaled_power_matrix r v)ᵀ * (power_matrix_sieve_constructions r)⁻¹ := by rw [h1, Matrix.one_mul]

theorem matrix_vector_inverse_roundtrip (r : ℕ) (y : Fin (r + 1) → ℝ) : power_matrix_sieve_constructions r *ᵥ ((power_matrix_sieve_constructions r)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (is_invertible r), Matrix.one_mulVec]

theorem inverse_transformed_norm_equals (r : ℕ) (v : Fin 3) (y : Fin (r + 1) → ℝ) :
    ∑ l, ((scaled_power_matrix r v)⁻¹ *ᵥ y) l ^ 2 = quadratic_form_eval_sieve_constructions r y := by
  have h := taylor_expansion_coefficients.weighted_quadratic_form_identity (scaled_power_matrix r v) (fun _ => 1) ((power_matrix_sieve_constructions r)⁻¹ *ᵥ y)
  rw [Matrix.diagonal_one, Matrix.mul_one, tensor_product_polynomials.matrix_times_transpose_identity, matrix_vector_inverse_roundtrip,
    dotProduct_comm] at h
  rw [inverse_via_transpose, ← Matrix.mulVec_mulVec, quadratic_form_eval_sieve_constructions, ← h]
  simp only [one_mul]

theorem weighted_quadratic_identity (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ∑ v, complement_weight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((scaled_power_matrix r v)⁻¹ *ᵥ y) l ^ 2 =
      r * quadratic_form_eval_sieve_constructions r y := by
  have boolean_component_weight : ∀ v, ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((scaled_power_matrix r v)⁻¹ *ᵥ y) l ^ 2 =
      ((power_matrix_sieve_constructions r)⁻¹ *ᵥ y) ⬝ᵥ ((scaled_power_matrix r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
        (scaled_power_matrix r v)ᵀ) *ᵥ ((power_matrix_sieve_constructions r)⁻¹ *ᵥ y)) := fun v => by
    rw [inverse_via_transpose, ← Matrix.mulVec_mulVec]
    exact taylor_expansion_coefficients.weighted_quadratic_form_identity _ _ _
  simp only [boolean_component_weight]
  refine (taylor_expansion_coefficients.sum_scaled_quadratic_forms complement_weight (fun v => scaled_power_matrix r v *
    Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) * (scaled_power_matrix r v)ᵀ)
    ((power_matrix_sieve_constructions r)⁻¹ *ᵥ y)).trans ?_
  beta_reduce
  rw [tensor_product_polynomials.weighted_matrix_sum_identity, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    matrix_vector_inverse_roundtrip, quadratic_form_eval_sieve_constructions, dotProduct_comm]

theorem norm_equivalence_bound_sieve_constructions : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (y : Fin (r + 1) → ℝ),
    quadratic_form_eval_sieve_constructions r y ≤ C ^ r * ∑ l, y l ^ 2 ∧ ∑ l, y l ^ 2 ≤ C ^ r * quadratic_form_eval_sieve_constructions r y := by
  obtain ⟨K, hK, hb⟩ := norm_equivalence_bounds.norm_equivalence_exists_K
  refine ⟨K, hK, fun r y => ?_⟩
  have hy : scaled_power_matrix r 2 *ᵥ ((scaled_power_matrix r 2)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (matrix_is_invertible r 2), Matrix.one_mulVec]
  have hq := inverse_transformed_norm_equals r 2 y
  obtain ⟨h1, h2⟩ := hb r ((scaled_power_matrix r 2)⁻¹ *ᵥ y)
  rw [hy, hq] at h1
  rw [hy, hq] at h2
  exact ⟨h2, h1⟩

theorem sum_log_sd_independent_of_v (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) :=
  determinant_log_sum.sum_log_sd_independent_of_v r v v'

theorem weighted_log_sd_sum_identity (r : ℕ) (v' : Fin 3) :
    ∑ v, complement_weight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (triangular_number_shifted r : ℝ) * combined_subspace :=
  determinant_log_sum.weighted_log_sd_sum_identity r v'

theorem sum_log_ratio_equals_constant : ∑ v, complement_weight v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = combined_subspace :=
  determinant_log_sum.sum_log_ratio_equals_constant

end spectral_character_approximation.Filter
