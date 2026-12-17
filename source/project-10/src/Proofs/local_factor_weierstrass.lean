module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd MonoidAlgebra

private theorem neg_cond_implies_p_sq_divides_disc {p : ℕ} {A B : ℤ}
    (h : ¬ not_highly_divisible p A B) : (p : ℤ) ^ 2 ∣ elliptic_curve_discriminant A B := by
  obtain ⟨hA, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [not_highly_divisible] using h
  have hA' : (p : ℤ) ^ 2 ∣ A ^ 3 :=
    ((pow_dvd_pow _ (by norm_num)).trans hA).trans (dvd_pow_self A three_ne_zero)
  have hB' : (p : ℤ) ^ 2 ∣ B ^ 2 :=
    ((pow_dvd_pow _ (by norm_num)).trans hB).trans (dvd_pow_self B two_ne_zero)
  exact dvd_add (dvd_mul_of_dvd_right hA' 4) (dvd_mul_of_dvd_right hB' 27)

private theorem not_highly_divisible_implies_special_prime {p : ℕ} {A B : ℤ} (h : ¬ not_highly_divisible p A B) :
    is_special_prime_weierstrass_curve_modular_arithmetic p A B := by
  obtain ⟨-, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [not_highly_divisible] using h
  exact Or.inr ⟨neg_cond_implies_p_sq_divides_disc h,
    fun _ ↦ (pow_dvd_pow _ (by norm_num)).trans hB⟩

private noncomputable def local_factor_def_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p e : ℕ) : MonoidAlgebra ℝ ℝ :=
  single (local_weight_weierstrass_curve_modular_arithmetic f p e A B) (local_sign p e A B : ℝ)

private theorem local_factor_at_zero (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p : ℕ) : local_factor_def_weierstrass_curve_modular_arithmetic f A B p 0 = 1 := by
  simp [local_factor_def_weierstrass_curve_modular_arithmetic, local_weight_weierstrass_curve_modular_arithmetic, local_sign, one_def]

private theorem factorization_product_equals_single (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (n : ℕ) :
    n.factorization.prod (local_factor_def_weierstrass_curve_modular_arithmetic f A B) = single (global_weight f n A B) (global_sign n A B : ℝ) := by
  change (n.factorization.prod fun p e ↦ single (local_weight_weierstrass_curve_modular_arithmetic f p e A B) (local_sign p e A B : ℝ)) = _
  rw [finsuppProd_single]
  simp [global_weight, global_sign, Finsupp.prod]

private noncomputable def apply_function_to_algebra (φ : ℝ → ℝ) (x : MonoidAlgebra ℝ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ φ x.coeff

private theorem apply_function_to_single (φ : ℝ → ℝ) (v a : ℝ) :
    apply_function_to_algebra φ (single v a) = a * φ v := by
  simp [apply_function_to_algebra, coeff_single, Finsupp.linearCombination_single]

private theorem apply_function_additive {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι)
    (x : ι → MonoidAlgebra ℝ ℝ) : apply_function_to_algebra φ (∑ i ∈ s, x i) = ∑ i ∈ s, apply_function_to_algebra φ (x i) := by
  simp [apply_function_to_algebra, coeff_sum, map_sum]

private theorem prime_power_divisibility_bound_weierstrass_curve_modular_arithmetic (hI : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) {A B : ℤ}
    (hD : elliptic_curve_discriminant A B ≠ 0) {p : ℕ} (hp : p.Prime) (hs : is_special_prime_weierstrass_curve_modular_arithmetic p A B) :
    p ^ (adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2) ∣ 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 := by
  obtain ⟨left_kernel_of_one_minus_eps, hloc⟩ := hI A B hD
  obtain ⟨hfac, -, -, h_intro_var_6⟩ := hloc p hp
  have hpi : p ^ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B ∣ (elliptic_curve_discriminant A B).natAbs :=
    (hfac ▸ Nat.ordProj_dvd (reduced_resultant A B) p).trans (Dvd.intro_left _ left_kernel_of_one_minus_eps)
  rw [pow_add]
  by_cases h5 : p < 5
  · have h_radical_pos : p ^ 2 ∣ 36 := by
      have := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rw [mul_comm]
    exact mul_dvd_mul h_radical_pos (hpi.trans (dvd_pow_self _ three_ne_zero))
  · have h1 : adjusted_exponent_weierstrass_curve_modular_arithmetic p A B ≠ 0 := by have := (h_intro_var_6 (by omega)).mp hs; omega
    have h_dvd_discr : p ∣ (elliptic_curve_discriminant A B).natAbs := (dvd_pow_self p h1).trans hpi
    rw [show (elliptic_curve_discriminant A B).natAbs ^ 3 = (elliptic_curve_discriminant A B).natAbs * (elliptic_curve_discriminant A B).natAbs ^ 2 by
      ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpi (pow_dvd_pow_of_dvd h_dvd_discr 2)) 36

private theorem local_factor_sum_formula (hI : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : elliptic_curve_discriminant A B ≠ 0) {p : ℕ} (hp : p ∈ (36 * (elliptic_curve_discriminant A B).natAbs ^ 3).primeFactors) :
    ∑ e ∈ Finset.range ((36 * (elliptic_curve_discriminant A B).natAbs ^ 3).factorization p + 1),
        local_factor_def_weierstrass_curve_modular_arithmetic f A B p e =
      single ((p : ℝ) ^ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0))
        (indicator_prop (not_highly_divisible p A B)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hM : 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨v, boolean_component_weight⟩ := Nat.exists_eq_add_of_le'
    ((hp'.dvd_iff_one_le_factorization hM).mp (Nat.dvd_of_mem_primeFactors hp))
  rw [boolean_component_weight, Finset.sum_range_succ', Finset.sum_range_succ']
  by_cases hs : is_special_prime_weierstrass_curve_modular_arithmetic p A B
  · have hlt : adjusted_exponent_weierstrass_curve_modular_arithmetic p A B < v := by
      have := (hp'.pow_dvd_iff_le_factorization hM).mp (prime_power_divisibility_bound_weierstrass_curve_modular_arithmetic hI hD hp' hs)
      omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hlt) fun e _ he ↦ by
      simp [local_factor_def_weierstrass_curve_modular_arithmetic, local_sign, Ne.symm he]]
    have h1 : local_sign p 1 A B = -1 := by simp [local_sign, hs]
    have h2 :
        (local_sign p (adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2) A B : ℝ) = indicator_prop (not_highly_divisible p A B) := by
      unfold local_sign indicator_prop
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hr : not_highly_divisible p A B
      · rw [ite_eq_left ⟨hD, hs, hr, rfl⟩, ite_eq_left hr, Int.cast_one]
      · rw [ite_eq_right fun h ↦ hr h.2.2.1, ite_eq_right hr, Int.cast_zero]
    have h3 : local_weight_weierstrass_curve_modular_arithmetic f p (adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 1 + 1) A B =
        (p : ℝ) ^ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) := by
      simp [local_weight_weierstrass_curve_modular_arithmetic]
    have h4 : local_weight_weierstrass_curve_modular_arithmetic f p 1 A B = 1 ∧ local_weight_weierstrass_curve_modular_arithmetic f p 0 A B = 1 ∧ local_sign p 0 A B = 1 := by
      simp [local_weight_weierstrass_curve_modular_arithmetic, local_sign]
    simp only [local_factor_def_weierstrass_curve_modular_arithmetic, zero_add, h1, h2, h3, h4]
    rw [add_assoc, ← single_add]
    simp
  · have h5 : ¬ p < 5 := fun h ↦ hs (Or.inl h)
    have h0 : adjusted_exponent_weierstrass_curve_modular_arithmetic p A B = 0 := by
      have := mt (((hI A B hD).2 p hp').2.2.2 (by omega)).mpr hs
      omega
    have hr : not_highly_divisible p A B := fun h ↦ hs (not_highly_divisible_implies_special_prime (not_not.mpr h))
    simp [local_factor_def_weierstrass_curve_modular_arithmetic, local_sign, local_weight_weierstrass_curve_modular_arithmetic, hs, h5, h0, hr, indicator_prop]

private theorem product_of_coefficients_equals_target {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) :
    ∏ p ∈ (36 * (elliptic_curve_discriminant A B).natAbs ^ 3).primeFactors, indicator_prop (not_highly_divisible p A B) =
      indicator_prop (no_high_power_divisibility A B) := by
  have hM : 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  by_cases h : no_high_power_divisibility A B
  · rw [indicator_prop, ite_eq_left h]
    exact Finset.prod_eq_one fun p hp ↦ by
      rw [indicator_prop,
        ite_eq_left (show not_highly_divisible p A B from h p (Nat.prime_of_mem_primeFactors hp))]
  · rw [indicator_prop, ite_eq_right h]
    obtain ⟨p, hp, hnr⟩ : ∃ p, p.Prime ∧ ¬ not_highly_divisible p A B := by
      simpa [no_high_power_divisibility, not_highly_divisible] using h
    have h_dvd_discr : p ∣ (elliptic_curve_discriminant A B).natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans (neg_cond_implies_p_sq_divides_disc hnr))
    refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, ?_, hM⟩) ?_
    · exact (h_dvd_discr.trans (dvd_pow_self _ three_ne_zero)).mul_left 36
    · rw [indicator_prop, ite_eq_right hnr]

private theorem product_of_prime_powers_formula (hI : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : elliptic_curve_discriminant A B ≠ 0) :
    ∏ p ∈ (36 * (elliptic_curve_discriminant A B).natAbs ^ 3).primeFactors,
        ((p : ℕ) : ℝ) ^ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      ((|elliptic_curve_discriminant A B| : ℤ) : ℝ) / product_of_powers_times_opaque f A B := by
  set M := 36 * (elliptic_curve_discriminant A B).natAbs ^ 3
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  obtain ⟨left_kernel_of_one_minus_eps, hloc⟩ := hI A B hD
  have j_squared_eq_neg_one : reduced_resultant A B ≠ 0 := right_ne_zero_of_mul (left_kernel_of_one_minus_eps.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have valuation_bound_submodule_2 : large_prime_factor_product A B ≠ 0 :=
    left_ne_zero_of_mul (left_kernel_of_one_minus_eps.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have theta_transform_law : reduced_resultant A B ∣ M :=
    ((Dvd.intro_left _ left_kernel_of_one_minus_eps).trans (dvd_pow_self _ three_ne_zero)).mul_left 36
  have h_third : ∏ p ∈ M.primeFactors, p ^ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B = reduced_resultant A B := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self j_squared_eq_neg_one]
    rw [Finsupp.prod_of_support_subset _ (by simpa using Nat.primeFactors_mono theta_transform_law hM) _
      fun _ _ ↦ pow_zero _]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(hloc p (Nat.prime_of_mem_primeFactors hp)).1]
  have h_small_prime_bound : ∏ p ∈ M.primeFactors, (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      2 ^ f 2 A B * 3 ^ f 3 A B := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ M.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) _, hM⟩,
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) _, hM⟩⟩
    rw [← Finset.prod_subset hsub fun p hp hn ↦ ?_, Finset.prod_pair (by norm_num)]
    · norm_num
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h5 : ¬ p < 5 := by
        intro h
        have := hp'.two_le
        interval_cases p <;> simp_all
        norm_num at hp'
      rw [ite_eq_right h5, pow_zero]
  have h_product_eq_result : ∏ p ∈ M.primeFactors, ((p : ℕ) : ℝ) ^ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B = reduced_resultant A B := by
    exact_mod_cast h_third
  rw [Finset.prod_div_distrib, h_small_prime_bound, h_product_eq_result, ← Int.natCast_natAbs, ← left_kernel_of_one_minus_eps, product_of_powers_times_opaque]
  push_cast
  field_simp

theorem factorization_and_divisor_sum_imply_divisor_identity : factorization_implies_divisor_sum := by
  intro hI hP f A B hD φ
  have hM : 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  have key := hP (MonoidAlgebra ℝ ℝ) (local_factor_def_weierstrass_curve_modular_arithmetic f A B) (local_factor_at_zero f A B) _ hM
  rw [Finset.prod_congr rfl fun p hp ↦ local_factor_sum_formula hI f hD hp, prod_single] at key
  calc ∑ n ∈ (36 * (elliptic_curve_discriminant A B).natAbs ^ 3).divisors,
        (global_sign n A B : ℝ) * φ (global_weight f n A B)
      = apply_function_to_algebra φ (∑ n ∈ (36 * (elliptic_curve_discriminant A B).natAbs ^ 3).divisors,
          n.factorization.prod (local_factor_def_weierstrass_curve_modular_arithmetic f A B)) := by
        simp only [apply_function_additive, factorization_product_equals_single, apply_function_to_single]
    _ = _ := by
        rw [key, apply_function_to_single, product_of_coefficients_equals_target hD, product_of_prime_powers_formula hI f hD]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
