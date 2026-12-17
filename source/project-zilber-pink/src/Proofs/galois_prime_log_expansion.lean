import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.artin_l_function_characters
import Proofs.inertia_galois_sum
import Proofs.frobenius_trace_bounds
import Proofs.ideal_norm_log_bound
import Proofs.height_one_spectrum_formula
import Proofs.sum_log_bound
import Proofs.artine_frobenius_prime_sum
import Proofs.log_discriminant_bounds

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem height_one_log_abs_norm_nonneg (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _

private theorem height_one_norm_bound (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := spectrum_fiber_properties.abs_norm_is_prime_power v
  rw [he]
  exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

private theorem sum_empty_when_power_exceeds {X : Type} [AddCommMonoid X] (a n : ℕ) (h : n < a)
    (f : ℕ → X) : ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => if_neg ?_
  have from_membership : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have : a ≤ a ^ k := Nat.le_self_pow from_membership a
  omega

private theorem finsupp_sum_to_finset_sum {X : Type} [AddCommMonoid X] (n M : ℕ) (hm_root : n ≤ M)
    (f : HeightOneSpectrum (𝓞 K) → ℕ → X) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) =
    ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro v boolean_component_weight
  rw [Function.mem_support] at boolean_component_weight
  by_contra hvs
  apply boolean_component_weight
  apply sum_empty_when_power_exceeds
  by_contra h
  exact hvs (hs v (by omega))

open scoped Classical in
private theorem galois_expansion_of (σ : Gal(L/K)) (n M : ℕ) (hm_root : n ≤ M)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    weighted_prime_power_log_sum σ n = ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) := by
  unfold weighted_prime_power_log_sum
  simp only [ite_and]
  exact finsupp_sum_to_finset_sum n M hm_root _ s hs

open scoped Classical in
private theorem per_term_imaginary_and_bound (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (n k : ℕ) (hk : 1 ≤ k) :
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k else 0).im = 0 ∧
    (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k else 0).re ∧
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k else 0).re -
      (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if v ∈ ramified_primes_set K L then (if Ideal.absNorm v.asIdeal ^ k = n then
        (Nat.card Gal(L/K) : ℝ) / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
  have hl := height_one_log_abs_norm_nonneg v
  by_cases boolean_component_weight : v ∈ ramified_primes_set K L
  · have hc : ¬ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ :=
      fun ⟨τ, _, hτ⟩ => ramified_not_fixed_by_frobenius boolean_component_weight τ hτ
    obtain ⟨h1, h2, h3⟩ := frobenius_trace_bounds hr hab σ v hk boolean_component_weight
    rw [if_pos boolean_component_weight, if_neg hc]
    split_ifs with hn
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1]
      refine ⟨by ring, by simpa using mul_nonneg hl h2, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp
  · rw [frobenius_trace_formula_unramified hr hab σ v hk boolean_component_weight, if_neg boolean_component_weight]
    split_ifs with hn hc
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp only [Complex.natCast_re, Complex.natCast_im]
      refine ⟨by ring, by rw [mul_comm], by rw [mul_comm]; simp⟩
    · simp
    · simp

theorem fourier_coefficient_sum_is_real (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (fourier_coefficient_sum hr σ n).im = 0 := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n).toFinset :=
    fun v boolean_component_weight => (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n).mem_toFinset.mpr boolean_component_weight
  rw [explicit_formula_height_one_spectrum, finsupp_sum_to_finset_sum n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k) _ hs,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (per_term_imaginary_and_bound hr hab σ v n k (Finset.mem_Icc.mp hk).1).1

theorem card_gal_times_le_re (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * weighted_prime_power_log_sum σ n ≤ (fourier_coefficient_sum hr σ n).re := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n).toFinset :=
    fun v boolean_component_weight => (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n).mem_toFinset.mpr boolean_component_weight
  rw [explicit_formula_height_one_spectrum, finsupp_sum_to_finset_sum n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k) _ hs,
    galois_expansion_of σ n n le_rfl _ hs, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (per_term_imaginary_and_bound hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.1

theorem abelian_galois_sum_bound (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((fourier_coefficient_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * weighted_prime_power_log_sum σ n) ≤
      2 * log_discriminant_langlands_hecke_rh L * Real.log x := by
  classical
  set N := ⌊x⌋₊ with card_def_2
  set g : ℝ := (Nat.card Gal(L/K) : ℝ) with g_def
  set R' := (ramified_primes_finite_artin_l_function_frobenius (K := K) (L := L)).toFinset with hR'
  set U := (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) N).toFinset ∪ R' with hU
  have hsU : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ N → v ∈ U :=
    fun v boolean_component_weight => Finset.mem_union_left _ ((spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) N).mem_toFinset.mpr boolean_component_weight)
  have reduce_polynomial_identity_to_S : ∀ n ∈ Finset.Iic N, (fourier_coefficient_sum hr σ n).re - g * weighted_prime_power_log_sum σ n ≤
      ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ ramified_primes_set K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
    intro n hn
    have hnN : n ≤ N := Finset.mem_Iic.mp hn
    rw [explicit_formula_height_one_spectrum, finsupp_sum_to_finset_sum n N hnN
      (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k) _ hsU,
      galois_expansion_of σ n N hnN _ hsU, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (per_term_imaginary_and_bound hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.2
  have h_len_eq : U.filter (· ∈ ramified_primes_set K L) = R' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, U, R']
    tauto
  have hg : 0 < g := by
    rw [g_def]; exact_mod_cast Nat.card_pos
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have h_descent_approx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_pos_n : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have h_mem_cast : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h_log_n_le_log_x : Real.log N ≤ Real.log x := Real.log_le_log h_pos_n h_descent_approx
  have hD : 0 ≤ log_discriminant_langlands_hecke_rh L := nonneg_of_invariant L
  have linear_le_tower : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (R'.card : ℝ) * Real.log 2 ≤ 2 / g * log_discriminant_langlands_hecke_rh L := by
    calc (R'.card : ℝ) * Real.log 2 = ∑ v ∈ R', Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R', Real.log (Ideal.absNorm v.asIdeal) := by
          refine Finset.sum_le_sum fun v _ => Real.log_le_log (by norm_num) ?_
          exact_mod_cast height_one_norm_bound v
      _ = ∑ᶠ v ∈ ramified_primes_set K L, Real.log (Ideal.absNorm v.asIdeal) :=
          (finsum_mem_eq_finite_toFinset_sum _ ramified_primes_finite_artin_l_function_frobenius).symm
      _ ≤ 2 / g * log_discriminant_langlands_hecke_rh L := log_ideal_norm_sum_bound
  have h3 : (R'.card : ℝ) * Real.log 2 * g ≤ 2 * log_discriminant_langlands_hecke_rh L := by
    have e : 2 / g * log_discriminant_langlands_hecke_rh L * g = 2 * log_discriminant_langlands_hecke_rh L := by field_simp
    calc (R'.card : ℝ) * Real.log 2 * g ≤ 2 / g * log_discriminant_langlands_hecke_rh L * g :=
          mul_le_mul_of_nonneg_right hcard hg.le
      _ = 2 * log_discriminant_langlands_hecke_rh L := e
  calc ∑ n ∈ Finset.Iic N, ((fourier_coefficient_sum hr σ n).re - g * weighted_prime_power_log_sum σ n)
      ≤ ∑ n ∈ Finset.Iic N, ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ ramified_primes_set K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) :=
        Finset.sum_le_sum reduce_polynomial_identity_to_S
    _ = ∑ v ∈ U, ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if v ∈ ramified_primes_set K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := Finset.sum_comm
    _ = ∑ v ∈ U, (if v ∈ ramified_primes_set K L then g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with boolean_component_weight
        · simp only [Finset.mul_sum, mul_ite, mul_zero]
        · simp
    _ = ∑ v ∈ R', g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [← Finset.sum_filter, h_len_eq]
    _ ≤ ∑ v ∈ R', g / 2 * Real.log N := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_log_bound_by_log_N _ N (height_one_norm_bound v)
    _ = (R'.card : ℝ) * (g / 2 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R'.card : ℝ) * g * Real.log N * (1 / 2) := by ring
    _ ≤ (R'.card : ℝ) * g * Real.log N * Real.log 2 :=
        mul_le_mul_of_nonneg_left linear_le_tower (by positivity)
    _ = ((R'.card : ℝ) * Real.log 2 * g) * Real.log N := by ring
    _ ≤ (2 * log_discriminant_langlands_hecke_rh L) * Real.log N := mul_le_mul_of_nonneg_right h3 h_mem_cast
    _ ≤ 2 * log_discriminant_langlands_hecke_rh L * Real.log x := mul_le_mul_of_nonneg_left h_log_n_le_log_x (by positivity)

end

end artin_l_function_frobenius
end invariant_function_structure
