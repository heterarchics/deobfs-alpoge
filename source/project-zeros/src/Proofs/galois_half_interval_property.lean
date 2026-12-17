module

public import Proofs.dirichlet_series_conv
public import Proofs.dedekind_zeta_continuation
public import Proofs.splitting_density_formula
public import Proofs.lattice_prime_log_bound
public import Proofs.prime_lseries_dirichlet
public import Proofs.half_plane_analytic_continuation
public import Proofs.zeta_log_derivative

@[expose] public section

namespace additive_combinatorics_sieve

open Complex LSeries NumberField

open scoped Classical in
theorem galois_field_property_at_half (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → sieve_inequality_with_arbitrary_subset (arith_frob_density L) (totally_split_primes_set L) δ) :
    generalized_rh_half_plane_nonvanishing K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set partial_sum_of_derivative_norms : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have h_card : partial_sum_of_derivative_norms.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [partial_sum_of_derivative_norms])
  have hm0 : 0 < m := Nat.card_pos
  have quadratic_form_real_part_nonnegativity : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨h_claim_3, h_shift_bound_3, -⟩ := galois_sum_multiplicative L
  have h_log_norm_sum_eq : ∀ p, ∑ c ∈ partial_sum_of_derivative_norms, arith_frob_density L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ partial_sum_of_derivative_norms)
      fun c _ _ => h_claim_3 c p).trans (h_shift_bound_3 p)
  have h_frob_density_le_one : ∀ c p, arith_frob_density L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => h_claim_3 c p) (Finset.mem_univ c)).trans (h_shift_bound_3 p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (splitting_count_number_field K p : ℝ) with hr
  have h_factorization_6 : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ partial_sum_of_derivative_norms, arith_frob_density L c p := by
    intro p hp h_dvd_discr
    exact splitting_density_formula L K hp (fun hd => h_dvd_discr (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ partial_sum_of_derivative_norms, arith_frob_density L c p = 0 := by
    intro p hpS hp
    have h_dvd_discr : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [h_factorization_6 p hp h_dvd_discr, sub_self]
  set exponential_growth_bound_height_bound_thue_siegel : ℕ → ℂ := prime_indicator_function fun p => (splitting_count_number_field K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => prime_indicator_function fun p => (arith_frob_density L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ partial_sum_of_derivative_norms, arith_frob_density L c p : ℝ) : ℂ) with hg
  have h_bound_instance : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have computable_bound_existence_established : ∀ p, p.Prime → ‖(splitting_count_number_field K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases h_dvd_discr : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) h_dvd_discr))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [h_factorization_6 p hp h_dvd_discr]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (h_log_norm_sum_eq p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(arith_frob_density L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (h_claim_3 c p)]
    exact h_frob_density_le_one c p
  have hsplit : logMul exponential_growth_bound_height_bound_thue_siegel = (n / m : ℂ) • (∑ c ∈ partial_sum_of_derivative_norms, logMul (a c)) + logMul (prime_indicator_function g) := by
    funext k
    simp only [logMul, hfK, ha, hg, prime_indicator_function, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have h_log_bound_77 : logMul (prime_indicator_function g) = prime_indicator_function fun p => log p * g p := by
    funext k
    simp only [logMul, prime_indicator_function]
    split_ifs <;> simp
  have h_log_bound_nonneg : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [h_bound_instance p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (prime_indicator_function g))) := by
    rw [h_log_bound_77]
    exact LSeries_differentiable_finite_support h_log_bound_nonneg
  have hQ := lattice_is_finite L
  have h_galois_mul := galois_sum_multiplicative L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul exponential_growth_bound_height_bound_thue_siegel) w - 1 / (w - 1) := by
    intro δ hδ h_delta_prime_bound
    choose u hud hu using fun c =>
      dirichlet_series_convergence_right_half_plane h_galois_mul hQ hδ h_delta_prime_bound.le (h δ hδ h_delta_prime_bound) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ partial_sum_of_derivative_norms, u c w + LSeries (logMul (prime_indicator_function g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        log_mul_LSeries_summable (hab c) hw
      have hsg : LSeriesSummable (logMul (prime_indicator_function g)) w :=
        log_mul_LSeries_summable (prime_coeff_bound_by_finset_sum h_bound_instance) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := tsum_primes_eq_lseries (fun k => (arith_frob_density L c k * Real.log k : ℂ)) w
        have e2 := log_mul_prime_indicator (arith_frob_density L c)
        rw [hu c w hw, hcard, e1, show a c = prime_indicator_function fun k => (arith_frob_density L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, h_card, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, h_log_height_bound_8, h_option_equiv_eq⟩ := analytic_continuation_extension_additive_combinatorics_sieve hcont
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, h_div_case, hζ⟩ := dedekind_zeta_analytic_continuation K
  have habs : abscissaOfAbsConv exponential_growth_bound_height_bound_thue_siegel ≤ 1 := bounded_prime_coeff_abscissa_le_one computable_bound_existence_established
  refine zeta_function_log_deriv_condition K (P := LSeries exponential_growth_bound_height_bound_thue_siegel) (h := height_bound_with_discriminant_height_and_lattice_definitions) (G := G) h_div_case h_log_height_bound_8
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := exponential_growth_bound_height_bound_thue_siegel) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [h_option_equiv_eq w hw]
    ring
  · have eval_rename_sum_inr_eq_aeval_map := tsum_primes_eq_lseries (fun k => (splitting_count_number_field K k : ℂ)) w
    rw [hζ w hw, eval_rename_sum_inr_eq_aeval_map]

end additive_combinatorics_sieve
