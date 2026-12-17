import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.dirichlet_series_log_identity

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma finitely_many_primes_dividing_n (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h0
  exact (Ideal.finite_factors hI).subset fun v boolean_component_weight => Ideal.dvd_span_singleton.mpr boolean_component_weight

private lemma height_one_norm_bound (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma von_mangoldt_ideal_factorization (N : ℕ) (hN : N ≠ 0) (n : ℕ) :
    (truncated_log_prime_counting_function N K n : ℂ) / (Real.log n : ℂ) =
      ∑ v ∈ (finitely_many_primes_dividing_n (K := K) N hN).toFinset, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  classical
  have hB := finitely_many_primes_dividing_n (K := K) N hN
  unfold truncated_log_prime_counting_function
  rw [finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    have h_weight_cond_3 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp boolean_component_weight
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have from_membership : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · rw [ite_eq_left ⟨h_weight_cond_3, h⟩, ite_eq_left h]
      subst h
      have h2 := height_one_norm_bound v
      have hlt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
      have nonvanishing_log_representation : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Real.log_pos hlt).ne'
      have h_log_bound_55 : ((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr nonvanishing_log_representation
      have transition_matrix_existence : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
      simp
  · intro v boolean_component_weight
    rw [Set.Finite.coe_toFinset]
    by_contra h_mu_prop_2
    exact boolean_component_weight (Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => h_mu_prop_2 h'.1)

private lemma von_mangoldt_as_function_sum (N : ℕ) (hN : N ≠ 0) :
    (fun n : ℕ ↦ (truncated_log_prime_counting_function N K n : ℂ) / (Real.log n : ℂ)) =
      ∑ v ∈ (finitely_many_primes_dividing_n (K := K) N hN).toFinset, fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  funext n
  rw [Finset.sum_apply]
  exact von_mangoldt_ideal_factorization N hN n

theorem von_mangoldt_ls_series_summable {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n ↦ (truncated_log_prime_counting_function N K n : ℂ) / (Real.log n : ℂ)) s := by
  rw [von_mangoldt_as_function_sum N hN]
  exact LSeriesSummable.sum fun v _ => (dirichlet_series_log_identity (height_one_norm_bound v) hs).summable

open scoped Classical in
theorem von_mangoldt_ls_series_euler_product {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun n ↦ (truncated_log_prime_counting_function N K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0 := by
  have hB := finitely_many_primes_dividing_n (K := K) N hN
  rw [von_mangoldt_as_function_sum N hN,
    LSeries_sum fun v _ => (dirichlet_series_log_identity (height_one_norm_bound v) hs).summable,
    finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    have h_weight_cond_3 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp boolean_component_weight
    rw [ite_eq_left h_weight_cond_3]
    exact (dirichlet_series_log_identity (height_one_norm_bound v) hs).tsum_eq
  · intro v boolean_component_weight
    rw [Set.Finite.coe_toFinset]
    by_contra h_mu_prop_2
    exact boolean_component_weight (ite_eq_right h_mu_prop_2)

end extended_scheme_height_properties

end invariant_function_structure
