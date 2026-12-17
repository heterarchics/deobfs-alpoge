module
public import Proofs.binary_form_height_bound
public import Proofs.valuation_height_properties
public import Proofs.valuation_height_decay
public import Proofs.height_extension_invariance_2
public import Proofs.fiber_height_one_primes
public import Proofs.root_in_number_field

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

private noncomputable def cubic_polynomial_int (A B : ℤ) : ℤ[X] := X ^ 3 + C A * X + C B

private theorem cubic_polynomial_int_map_to_rational (A B : ℤ) :
    (cubic_polynomial_int A B).map (Int.castRingHom ℚ) = X ^ 3 + C (A : ℚ) * X + C (B : ℚ) := by
  simp [cubic_polynomial_int]

private theorem cubic_separable_when_discriminant_nonzero {a b : ℚ} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (X ^ 3 + C a * X + C b : ℚ[X]).Separable := by
  have hd : derivative (X ^ 3 + C a * X + C b : ℚ[X]) = 3 * X ^ 2 + C a := by
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X]
    simp only [Nat.cast_ofNat, zero_mul, mul_one, zero_add, add_zero]
    rw [show (C 3 : ℚ[X]) = 3 from map_ofNat C 3]
  have key : (-18 * C a * X + 27 * C b) * (X ^ 3 + C a * X + C b) +
      (6 * C a * X ^ 2 - 9 * C b * X + 4 * C a ^ 2) * (3 * X ^ 2 + C a) =
      C (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  refine ⟨C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (-18 * C a * X + 27 * C b),
    C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (6 * C a * X ^ 2 - 9 * C b * X + 4 * C a ^ 2), ?_⟩
  have hinv : C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * C (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  rw [hd]
  linear_combination C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * key + hinv

theorem existence_implies_height_bound : existence_implies_elliptic_curve_height_bound := by
  rintro ⟨c, hc⟩
  refine ⟨|c| * (1 / Real.log 2 + 4), ?_⟩
  intro A B x y hD hxy H hA hB
  set f : ℚ[X] := (cubic_polynomial_int A B).map (Int.castRingHom ℚ) with hf_def
  have hf : f = X ^ 3 + C (A : ℚ) * X + C (B : ℚ) := cubic_polynomial_int_map_to_rational A B
  have h_bound_22 : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hD
  have h_nat_degree_bound : f.Monic := by rw [hf]; monicity!
  have total_coeff_degree : f.natDegree = 3 := by rw [hf]; compute_degree!
  have hsq : Squarefree f := by rw [hf]; exact (cubic_separable_when_discriminant_nonzero h_bound_22).squarefree
  have hint : ∀ i, IsIntegral ℤ (f.coeff i) := by
    intro i
    rw [hf_def, coeff_map, eq_intCast, ← eq_intCast (algebraMap ℤ ℚ)]
    exact isIntegral_algebraMap
  have hSI : ∀ n : ℤ, integral_outside_set (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (n : ℚ) := by
    intro n v _
    have : (n : ℚ) = algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ) := by simp
    rw [this]
    exact v.valuation_le_one _
  have heq : (y : ℚ) ^ 2 = f.eval (x : ℚ) := by
    rw [hf]; simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]; exact_mod_cast hxy
  have h := hc ℚ (finrank_self ℚ) f h_nat_degree_bound total_coeff_degree hsq hint ∅ 2 x y rfl (hSI x) (hSI y) heq
  simp only [Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, add_zero,
    sum_log_abs_norm_valuation_height_bounds_5, Finset.sum_empty, zero_div] at h
  rw [height_int_le_natAbs_mul_log2] at h
  set L := Real.log (max H 2) with hL
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right _ _)
  have hcoeff : ∀ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i) ≤ L := by
    intro i hi
    rw [total_coeff_degree, Finset.mem_range] at hi
    rw [hf_def, coeff_map, eq_intCast, height_int_le_natAbs_mul_log2]
    apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _))
    apply max_le _ (le_trans one_le_two (le_max_right _ _))
    have h_subgroup_le : |(A : ℝ)| ≤ max H 2 := le_trans hA (le_max_left _ _)
    have b_lt_h : |(B : ℝ)| ≤ max H 2 := le_trans hB (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ max H 2 := le_trans zero_le_two (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ max H 2 := le_trans one_le_two (le_max_right _ _)
    interval_cases i <;>
      simp only [cubic_polynomial_int, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;>
      norm_num [h_subgroup_le, b_lt_h, h1]
  have hsum : poly_height f ≤ 4 * L := by
    have := Finset.sum_le_card_nsmul _ _ _ hcoeff
    simpa [poly_height, total_coeff_degree] using this
  have sum_abs_nonneg : 0 ≤ poly_height f := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  calc Real.log (max |(x : ℝ)| 1) ≤ c * (1 + poly_height f) := by simpa using h
    _ ≤ |c| * (1 + poly_height f) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    _ ≤ |c| * (L / Real.log 2 + 4 * L) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
        have : 1 ≤ L / Real.log 2 := (one_le_div h_log_two_nonneg).2 hL2
        linarith
    _ = |c| * (1 / Real.log 2 + 4) * L := by ring

end valuation_height_bounds_4
