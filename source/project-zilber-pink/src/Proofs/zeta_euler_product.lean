import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.von_mangoldt_euler_product

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma finitely_many_primes_dividing_n (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors h0).subset ?_
  intro v boolean_component_weight
  exact Ideal.dvd_span_singleton.mpr boolean_component_weight

private lemma finite_place_norm_gt_one_finite_place_norm_bounds_3 (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

private lemma norm_pow_neg_s_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h1 := finite_place_norm_gt_one_finite_place_norm_bounds_3 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast h1
  · rw [Complex.neg_re]; linarith

private lemma one_minus_norm_pow_neg_s_ne_zero (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have := norm_pow_neg_s_lt_one v hs
  rw [h', norm_one] at this
  exact lt_irrefl _ this

private lemma zeta_factorization_product_formula (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    partial_euler_product N K s = ∏ v ∈ (finitely_many_primes_dividing_n (K := K) N hN).toFinset,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  unfold partial_euler_product
  rw [finprod_eq_prod_of_mulSupport_subset (s := (finitely_many_primes_dividing_n (K := K) N hN).toFinset)]
  · apply Finset.prod_congr rfl
    intro v boolean_component_weight
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using boolean_component_weight
    simp only [hv', ↓reduceIte]
  · intro v boolean_component_weight
    simp only [Function.mem_mulSupport] at boolean_component_weight
    have boolean_component_weight : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at boolean_component_weight
    rw [Set.Finite.coe_toFinset]
    exact boolean_component_weight

open scoped Classical in
private lemma log_sum_finsupp_to_finset (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0) =
      ∑ v ∈ (finitely_many_primes_dividing_n (K := K) N hN).toFinset,
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  rw [finsum_eq_sum_of_support_subset (s := (finitely_many_primes_dividing_n (K := K) N hN).toFinset)]
  · apply Finset.sum_congr rfl
    intro v boolean_component_weight
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using boolean_component_weight
    simp only [hv', ↓reduceIte]
  · intro v boolean_component_weight
    simp only [Function.mem_support] at boolean_component_weight
    have boolean_component_weight : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at boolean_component_weight
    rw [Set.Finite.coe_toFinset]
    exact boolean_component_weight

theorem zeta_exponential_series_identity {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    partial_euler_product N K s =
      exp (-LSeries (fun n ↦ (truncated_log_prime_counting_function N K n : ℂ) / (Real.log n : ℂ)) s) := by
  classical
  rw [von_mangoldt_ls_series_euler_product hN hs, log_sum_finsupp_to_finset N hN s, zeta_factorization_product_formula N hN s,
    Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Complex.exp_log (one_minus_norm_pow_neg_s_ne_zero v hs)]

theorem zeta_function_differentiable {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (partial_euler_product N K) := by
  have h : partial_euler_product N K = ∏ v ∈ (finitely_many_primes_dividing_n (K := K) N hN).toFinset,
      (fun s : ℂ ↦ 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply, zeta_factorization_product_formula N hN s]
  rw [h]
  apply Differentiable.finsetProd
  intro v _
  have kernel_nonzero : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := finite_place_norm_gt_one_finite_place_norm_bounds_3 v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl kernel_nonzero))

theorem zeta_function_nonzero {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) : partial_euler_product N K s ≠ 0 := by
  rw [zeta_exponential_series_identity hN hs]
  exact Complex.exp_ne_zero _

end extended_scheme_height_properties

end invariant_function_structure
