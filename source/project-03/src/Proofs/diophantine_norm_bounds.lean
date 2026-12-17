module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

private theorem norm_sum_expansion {Φ : MvPolynomial (Fin 2) ℤ} {s : Finset (Fin 2 →₀ ℕ)}
    (h : Φ.support ⊆ s) : continuity_law_structure Φ = ∑ m ∈ s, |(Φ.coeff m : ℝ)| := by
  unfold continuity_law_structure
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem norm_triangle_inequality_diophantine_approximation_bounds_3 (p q : MvPolynomial (Fin 2) ℤ) : continuity_law_structure (p + q) ≤ continuity_law_structure p + continuity_law_structure q := by
  classical
  rw [norm_sum_expansion (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    norm_sum_expansion (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    norm_sum_expansion (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem norm_monomial_bound_diophantine_approximation_bounds_3_3 (s : Fin 2 →₀ ℕ) : continuity_law_structure (monomial s (1 : ℤ)) ≤ 1 := by
  rw [norm_sum_expansion MvPolynomial.support_monomial_subset]
  simp

theorem norm_specific_polynomial_bound : continuity_law_structure (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
  have hm : ∀ i j k : Fin 2, (X i * X j * X k : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    intro i j k
    simp only [X, monomial_mul, mul_one]
  rw [mul_add, hm, hm]
  refine (norm_triangle_inequality_diophantine_approximation_bounds_3 _ _).trans ?_
  linarith [norm_monomial_bound_diophantine_approximation_bounds_3_3 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1),
    norm_monomial_bound_diophantine_approximation_bounds_3_3 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)]

theorem log_product_prime_factors (n : ℕ) :
    defect_sum (2 - 1) (n : ℤ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  unfold defect_sum
  rw [Int.natAbs_cast, Nat.cast_prod, Real.log_prod (fun l hl => by
    exact_mod_cast (Nat.mem_primeFactors.mp hl).1.ne_zero)]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn hd
  rw [show min (2 - 1) (n.factorization l) = 1 by omega]
  simp

theorem conditional_main_result_diophantine_approximation_bounds_3 (hX : height_bound_framework 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) : specific_admissibility_main := by
  intro C hC t a b c ha hb hab hc h_height_error_eq
  have h_intro_26 : (c : ℤ) = a + b := by exact_mod_cast hc.symm
  have hcR : (c : ℝ) = a + b := by exact_mod_cast hc.symm
  have h_ceil_bound_2 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_ceil_bound_3 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by rw [hcR]; linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcop : IsCoprime (a : ℤ) (-(c : ℤ)) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    exact ⟨u - v, -v, by rw [h_intro_26]; linear_combination huv⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval_two_var (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) = ((a * b * c : ℕ) : ℤ) := by
    simp [eval_two_var, h_intro_26]
    try ring
  have kernel_nonzero : eval_two_var (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) ≠ 0 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hmax : max_abs_int_pair (a : ℤ) (-(c : ℤ)) = c := by
    unfold max_abs_int_pair
    push_cast
    rw [abs_neg, abs_of_nonneg h_ceil_bound_2.le, abs_of_nonneg hcpos.le]
    exact max_eq_right (by rw [hcR]; linarith)
  have hLc : Real.log (continuity_law_structure (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) ≤ 1 := by
    have h0 : 0 ≤ continuity_law_structure (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h, norm_specific_polynomial_bound]
  have valuation_compat_3 : (0 : ℝ) ≤ (C 2 3 (40 * t + 39) : ℝ) := Nat.cast_nonneg _
  have log_inequality : (C 2 3 (40 * t + 39) : ℝ) * (1 + Real.log (continuity_law_structure (X 0 * X 1 * (X 0 + X 1)))) ≤
      Real.log (max_abs_int_pair (a : ℤ) (-(c : ℤ))) := by
    rw [hmax]
    have h2 : ((auxiliary_expression_t C t : ℕ) : ℝ) = 2 * (C 2 3 (40 * t + 39) : ℝ) + 8 * t + 10 := by
      simp [auxiliary_expression_t]
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (continuity_law_structure (X 0 * X 1 * (X 0 + X 1) :
      MvPolynomial (Fin 2) ℤ)) ≤ 2 by linarith) valuation_compat_3]
  have hk : admissible_condition 2 3 (Real.sqrt 6) := Or.inr ⟨rfl, by norm_num⟩
  have main := hC 2 3 (40 * t + 39) le_rfl le_rfl (Real.sqrt 6) hk _ hX (a : ℤ) (-(c : ℤ)) hcop kernel_nonzero log_inequality
  rw [hmax, homogeneous_form_eval_diophantine_approximation_main_2, log_product_prime_factors] at main
  have hβ : (1 : ℝ) / (((40 * t + 39 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) / 40 := by
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [hβ] at main
  have delta_bound_hypothesis : (0 : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [← Real.log_lt_log_iff hcpos (Real.rpow_pos_of_pos delta_bound_hypothesis _), Real.log_rpow delta_bound_hypothesis]
  have l_pos : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  set L := Real.log (c : ℝ)
  set R := Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  set e := 1 / ((t : ℝ) + 1) with he
  set s := Real.sqrt 6 with hs
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have h_dual_pair : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_s_gt : 2.44 < s := by nlinarith
  have h_shape_classify : s < 2.45 := by nlinarith
  have main' : (3 - s - 2 * (e / 40)) * L < R := by
    have := main
    push_cast at this
    linarith
  have hθ : 0 < 3 - s := by linarith
  have opaque_X_property_from_group_data : 0 ≤ (3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20 := by
    nlinarith [mul_le_of_le_one_left hθ.le he1]
  have sieve_nonzero_cond : 0 ≤ e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) := by
    have : e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) =
        e * ((3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20) := by ring
    rw [this]
    exact mul_nonneg he0.le opaque_X_property_from_group_data
  have h_aeval_invariance : 0 < 1 + e * (3 - s) := by positivity
  have key : (3 - s) * L < (1 + e * (3 - s)) * R := by
    nlinarith [mul_lt_mul_of_pos_left main' h_aeval_invariance, mul_nonneg sieve_nonzero_cond l_pos]
  rw [div_add' _ _ _ hθ.ne', div_mul_eq_mul_div, lt_div_iff₀ hθ]
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2
