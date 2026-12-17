import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.height_one_spectrum_norm

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

theorem prime_power_norm_membership (v : HeightOneSpectrum (𝓞 K)) {p j k : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (h : Ideal.absNorm v.asIdeal ^ j = p ^ k) : (p : 𝓞 K) ∈ v.asIdeal := by
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ^ j ∈ v.asIdeal :=
    Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) j (by omega)
  have hpk : (p : 𝓞 K) ^ k ∈ v.asIdeal := by
    have h' : ((Ideal.absNorm v.asIdeal ^ j : ℕ) : 𝓞 K) = ((p ^ k : ℕ) : 𝓞 K) := by rw [h]
    push_cast at h'
    rwa [← h']
  exact v.isPrime.mem_of_pow_mem k hpk

theorem coprime_not_in_ideal (v : HeightOneSpectrum (𝓞 K)) {p N : ℕ}
    (hp : (p : 𝓞 K) ∈ v.asIdeal) (h_prime_contains : p.Coprime N) : (N : 𝓞 K) ∉ v.asIdeal := by
  intro hN
  have hc : IsCoprime (p : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr h_prime_contains
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (a : 𝓞 K) * (p : 𝓞 K) + (b : 𝓞 K) * (N : 𝓞 K) = 1 := by
    have h2 := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at h2
    exact h2
  have house_one_le_one_house_function_and_theta_polynomials : (1 : 𝓞 K) ∈ v.asIdeal := by
    rw [← h1]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hp) (v.asIdeal.mul_mem_left _ hN)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr house_one_le_one_house_function_and_theta_polynomials)

theorem norm_power_is_prime_power_dedekind_zeta_analytic (v : HeightOneSpectrum (𝓞 K)) {j : ℕ} (hj : 1 ≤ j) :
    IsPrimePow (Ideal.absNorm v.asIdeal ^ j) := by
  obtain ⟨q, f, hq, hf, he⟩ := spectrum_fiber_properties.abs_norm_is_prime_power v
  rw [he, ← pow_mul]
  exact ⟨q, f * j, hq.prime, Nat.mul_pos hf (by omega), rfl⟩

end extended_scheme_height_properties

end invariant_function_structure
