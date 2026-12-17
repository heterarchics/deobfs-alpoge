module
public import Proofs.witt_vector_congruence_5

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def cross_rel (m : ℕ) : ℚ_[p] := (artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def recursive_sequence_def : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), recursive_sequence_def i * cross_rel p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem at_zero_eq_one_artin_hasse_witt_product : recursive_sequence_def p 0 = 1 := by simp [recursive_sequence_def]

theorem at_zero_eq_zero_artin_hasse_witt_product : cross_rel p 0 = 0 := by rw [cross_rel, witt_poly_coeff_zero_eq_zero hp.out.ne_zero]

theorem at_one_eq_one_artin_hasse_witt_product_2 : cross_rel p 1 = 1 := by
  rw [cross_rel, artin_hasse_polynomial, Finset.sum_range_one]
  simp

theorem coeff_of_equals {m J : ℕ} (h : m < p ^ J) :
    (artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) J).coeff m = cross_rel p m := by
  obtain ⟨q, hq⟩ := witt_poly_congruent_mod_x_pow_N (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)
  rw [cross_rel, ← sub_eq_zero, ← coeff_sub, hq, coeff_X_pow_mul']
  simp

theorem convolution_identity_artin_hasse_witt_product_3 (m : ℕ) : m * recursive_sequence_def p m = ∑ i ∈ Finset.range (m + 1), recursive_sequence_def p i * cross_rel p (m - i) := by
  rcases m with _ | n
  · simp [at_zero_eq_zero_artin_hasse_witt_product]
  have hn : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Finset.sum_range_succ, Nat.sub_self, at_zero_eq_zero_artin_hasse_witt_product, mul_zero, add_zero, Finset.sum_range, recursive_sequence_def]
  push_cast
  exact mul_div_cancel₀ _ hn

theorem one_preserves_form : recursive_sequence_def p 1 = 1 := by
  simpa [Finset.sum_range_succ, at_zero_eq_one_artin_hasse_witt_product, at_zero_eq_zero_artin_hasse_witt_product, at_one_eq_one_artin_hasse_witt_product_2] using convolution_identity_artin_hasse_witt_product_3 (p := p) 1

theorem exp_series_approximation_bound {N J : ℕ} (h : N ≤ p ^ J) : divisibility_condition_artin_hasse_witt_product N (predicate_monotone_in_radius_v2 (recursive_sequence_def p) N) (artin_hasse_polynomial p (fun _ => 1) J) :=
  trunc_satisfies_recurrence fun m hm => by
    rw [convolution_identity_artin_hasse_witt_product_3, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_of_equals (by omega)]

theorem exp_series_approximation_linear (N : ℕ) :
    divisibility_condition_artin_hasse_witt_product N (predicate_monotone_in_radius_v2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine trunc_satisfies_recurrence fun m _ => ?_
  rcases m with _ | m
  · simp
  rw [Finset.sum_eq_single_of_mem (m, 1) (by simp)]
  · have hf : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [coeff_natCast_mul, coeff_X_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rintro ⟨i, j⟩ hij kernel_nonzero
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_natCast_mul, coeff_X, if_neg, mul_zero, mul_zero]
    rintro rfl
    exact kernel_nonzero (by simp only [Prod.mk.injEq, and_true]; omega)

theorem exp_term_is_integral (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  have hf : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)
  have boolean_component_weight : padicValNat p (n + 1).factorial < n + 1 :=
    padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero
  refine ⟨⟨(p : ℚ_[p]) ^ n / (n + 1).factorial, ?_⟩, rfl⟩
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul hp0 (inv_ne_zero hf),
    Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, Padic.valuation_natCast]
  omega

theorem exp_series_congruent_one_mod_p (N : ℕ) : ∃ E : ℤ_[p][X],
    predicate_monotone_in_radius_v2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) =
      1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  choose e he using exp_term_is_integral (p := p)
  refine ⟨∑ i ∈ Finset.range N, C (e i) * X ^ (i + 1), ?_⟩
  rw [predicate_monotone_in_radius_v2, Finset.sum_range_succ', Polynomial.map_sum, Finset.mul_sum, add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, PadicInt.algebraMap_apply, he,
    ← C_eq_natCast, ← mul_assoc, ← C_mul, ← mul_div_assoc, ← pow_succ']

theorem frobenius_expansion_divisibility_artin_hasse_witt_product_3 (N : ℕ) : X ^ (N + 1) ∣ predicate_monotone_in_radius_v2 (recursive_sequence_def p) (N + 1) ^ p -
    expand ℚ_[p] p (predicate_monotone_in_radius_v2 (recursive_sequence_def p) (N + 1)) * predicate_monotone_in_radius_v2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have h0 : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have h1 : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have hS : (p : ℚ_[p][X]) * (artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) +
      (p : ℚ_[p][X]) * X = (p : ℚ_[p][X]) * artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [artin_hasse_polynomial, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp,
      ← pow_mul, ← pow_succ', pow_zero, pow_one, mul_add]
  have hR := ((exp_series_approximation_bound h0).comp 1 hp.out.ne_zero).mul (exp_series_approximation_linear (p := p) (N + 1))
  rw [hS, map_one, one_mul, ← expand_eq_comp_X_pow] at hR
  refine ((exp_series_approximation_bound h1).pow p).lift_ae_eq_implies_eq hR ?_ ?_
  · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_mul, expand_eval, zero_pow hp.out.ne_zero]
    simp [← coeff_zero_eq_eval_zero, trunc_coeff_below_N _ (by omega : 0 < N + 1), at_zero_eq_one_artin_hasse_witt_product]
  · simp [witt_poly_coeff_zero_eq_zero hp.out.ne_zero]

theorem polynomial_frobenius_expansion_mod_p (B : ℤ_[p][X]) :
    ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  obtain ⟨D, hD⟩ : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand,
      ZMod.expand_card, sub_self, coeff_zero]
  refine ⟨D, ?_⟩
  rw [← C_eq_natCast, ← hD]
  ring

theorem artin_hasse_coefficients_integral (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = recursive_sequence_def p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = recursive_sequence_def p (n + 1) := by
  obtain ⟨E, hE⟩ := exp_series_congruent_one_mod_p (p := p) (n + 1)
  obtain ⟨D, hD⟩ := polynomial_frobenius_expansion_mod_p (predicate_monotone_in_radius_v2 b (n + 1))
  set a := recursive_sequence_def p (n + 1)
  set B : ℚ_[p][X] := predicate_monotone_in_radius_v2 (recursive_sequence_def p) (n + 1) with hB
  have b_le_approximation : (predicate_monotone_in_radius_v2 b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [trunc_map_ring_hom_artin_hasse_witt_product]
    exact Finset.sum_congr rfl fun i hi => by
      beta_reduce
      rw [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hF : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_natCast, map_expand, b_le_approximation] using
      congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
  have hT : X ^ (n + 2) ∣
      (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, ← coeff_zero_eq_eval_zero, hB,
        trunc_coeff_below_N _ n.succ_pos, at_zero_eq_one_artin_hasse_witt_product]
      simp
    refine ⟨(p : ℚ_[p][X]) * C a * B' + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have hX : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    exact (pow_dvd_pow X (by nlinarith [hp.out.two_le])).mul_left _
  have hA := frobenius_expansion_divisibility_artin_hasse_witt_product_3 (p := p) (n + 1)
  rw [hE, trunc_succ_decompose, map_add, ← hB] at hA
  have hP : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (predicate_monotone_in_radius_v2 b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert (dvd_sub hA hT).add (hX.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap _ _)))
      using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, b_le_approximation, hF]
    ring
  have hc := X_pow_dvd_iff.1 hP (n + 1) (by omega)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one,
    mul_eq_zero] at hc
  exact ⟨_, (sub_eq_zero.1 (hc.resolve_left (by exact_mod_cast hp.out.ne_zero))).symm⟩

theorem artin_hasse_all_coefficients_integral (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = recursive_sequence_def p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨1, by rw [at_zero_eq_one_artin_hasse_witt_product, PadicInt.coe_one]⟩
    choose! b hb using ih
    exact artin_hasse_coefficients_integral n b hb

variable (p) in
theorem artin_hasse_approximation_existence : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, divisibility_condition_artin_hasse_witt_product (p ^ J) (predicate_monotone_in_radius_v2 b (p ^ J)) (artin_hasse_polynomial p (fun _ => 1) J) := by
  choose b hb using artin_hasse_all_coefficients_integral (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans at_zero_eq_one_artin_hasse_witt_product), Subtype.ext ((hb 1).trans one_preserves_form), fun J => ?_⟩
  refine divisibility_condition_artin_hasse_witt_product.of_injective_map (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [trunc_map_ring_hom_artin_hasse_witt_product, witt_map_ring_hom, map_one, PadicInt.algebraMap_apply, hb] using
    exp_series_approximation_bound (le_refl (p ^ J))

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
