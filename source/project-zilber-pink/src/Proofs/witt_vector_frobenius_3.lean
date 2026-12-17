import Proofs.unit_iff_nonzero_const_coeff
import Proofs.prime_kernel_square

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem pow_div_implies_pow_frobenius_div {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2

omit [NumberField 𝔽] in
private theorem prime_lies_in_kernel_of_ring_hom (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_over_Zp P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

private theorem exists_pth_power_mod_kernel (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_over_Zp P) (a : 𝓞 𝔽) :
    ∃ y, a - y ^ (P : ℕ) ∈ RingHom.ker (Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩) := by
  set 𝔭 := RingHom.ker (Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩)
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := prime_lies_in_kernel_of_ring_hom P τ
  have kernel_nonzero : 𝔭 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hP
    exact P.2.ne_zero (by exact_mod_cast hP)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := 𝔭.finiteQuotientOfFreeOfNeBot kernel_nonzero
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨z, hz⟩ := surjective_frobenius (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) (Ideal.Quotient.mk 𝔭 a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hz, frobenius_def]

theorem ring_hom_unique_by_zeroth_coefficient (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* witt_vector_over_Zp P) (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩)
  have hcoeff : ∀ x y : witt_vector_over_Zp P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : witt_vector_over_Zp P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, witt_vector_over_Zp.ideal_membership_iff_coeff_zero, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, P_holds_for_algebra_map⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (prime_lies_in_kernel_of_ring_hom P τ)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ideal.dvd_iff_le.2 hle
    have j_not_le_p : ¬ J ≤ 𝔭 := fun h_not_le_2 => prime_not_in_kernel_square P τ (by
      have h1 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := left_kernel_of_one_minus_eps ▸ Ideal.mem_span_singleton_self _
      rw [sq]
      exact Ideal.mul_mono_right h_not_le_2 h1)
    obtain ⟨s, witness_not_subset, hs⟩ := Set.not_subset.1 j_not_le_p
    refine ⟨s, hs, fun m hm => ?_⟩
    have h1 : m * s ∈ Ideal.span {((P : ℕ) : 𝓞 𝔽)} := left_kernel_of_one_minus_eps ▸ Ideal.mul_mem_mul hm witness_not_subset
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨z, by rw [mul_comm s, ← hz, mul_comm]⟩
  have hunit : IsUnit (τ s) := (witt_vector_over_Zp.unit_iff_nonzero_constant_coeff P _).2 fun h0 => hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, witt_vector_over_Zp.ideal_membership_iff_coeff_zero, hcoeff, h,
        sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := P_holds_for_algebra_map m hm
        have h1 : ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub,
            pow_succ' _ (k + 1)]
          exact mul_dvd_mul_left _ (ih z)
        have h2 : ((P : ℕ) : witt_vector_over_Zp P) ^ (k + 1 + 1) ∣ (τ s - τ' s) * τ' m := by
          rw [pow_succ]
          exact mul_dvd_mul (ih s) (hdvd m hm)
        have h3 : τ s * (τ m - τ' m) = (τ s * τ m - τ' s * τ' m) - (τ s - τ' s) * τ' m := by ring
        have h4 := dvd_sub h1 h2
        rw [← h3] at h4
        exact hunit.dvd_mul_left.1 h4
      intro a
      obtain ⟨y, hy⟩ := exists_pth_power_mod_kernel P τ a
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) +
          (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (pow_div_implies_pow_frobenius_div _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (witt_vector_over_Zp.divisible_by_all_powers_implies_zero_algebraic_number_theory_minkowski P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)

end bounded_height_framework.algebraic_number_theory_minkowski
