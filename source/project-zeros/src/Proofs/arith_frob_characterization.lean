module

public import Proofs.artin_l_function_series
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

namespace spectral_character_approximation.galois_l_function.euler_product_convergence.arithmetic_frobenius

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem arith_frob_characterization {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr M) {Q : Ideal (𝓞 M)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)) {σ : Gal(M/ℚ)}
    (hσ : IsArithFrobAt ℤ σ Q) (j : ℕ) (g : Gal(M/ℚ)) :
    (∀ y : 𝓞 M, g • y - y ^ (p ^ j) ∈ Q) ↔ g = σ ^ j := by
  haveI : Q.IsPrime := hQ.1
  have over_field := hQ.2.over
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← over_field, Int.card_ideal_quot]
  have hpQ : ((p : ℤ) : 𝓞 M) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := over_field ▸ Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  haveI : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) (Nat.prime_iff_prime_int.mp hp)).mp hd
      Q inferInstance hpQ
  have hiff : ∀ (h : Gal(M/ℚ)) (n : ℕ), (∀ y : 𝓞 M, h • y - y ^ n ∈ Q) ↔
      ∀ y : 𝓞 M, Ideal.Quotient.mk Q (h • y) = Ideal.Quotient.mk Q y ^ n := fun h n => by
    refine forall_congr' fun y => ?_
    rw [← map_pow, Ideal.Quotient.eq]
  have q_map_sigma_eq : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (σ • y) = Ideal.Quotient.mk Q y ^ p := by
    refine (hiff σ p).1 fun y => ?_
    have h := hσ y
    rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
  have house_pow_le_pow_house : ∀ (i : ℕ) (y : 𝓞 M),
      Ideal.Quotient.mk Q ((σ ^ i) • y) = Ideal.Quotient.mk Q y ^ (p ^ i) := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ' σ i, mul_smul, q_map_sigma_eq, ih, pow_succ p i, pow_mul]
  rw [hiff]
  refine ⟨fun H => ?_, fun hg => hg ▸ house_pow_le_pow_house j⟩
  have hτ : ∀ y : 𝓞 M, Ideal.Quotient.mk Q ((g * (σ ^ j)⁻¹) • y) = Ideal.Quotient.mk Q y := by
    intro y
    obtain ⟨z, rfl⟩ : ∃ z, y = (σ ^ j) • z := ⟨(σ ^ j)⁻¹ • y, (smul_inv_smul _ _).symm⟩
    rw [mul_smul, inv_smul_smul, H, house_pow_le_pow_house]
  have hfr : IsArithFrobAt ℤ (g * (σ ^ j)⁻¹ * σ) Q := fun x => by
    rw [MulSemiringAction.toAlgHom_apply, hcard, ← Ideal.Quotient.eq, map_pow, mul_smul, hτ, q_map_sigma_eq]
  have hcompl : Q.primeCompl ≤ nonZeroDivisors (𝓞 M) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Q.zero_mem)
  have heq := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hfr hσ hcompl
  have hfix : ∀ y : 𝓞 M, (g * (σ ^ j)⁻¹) • y = y := by
    intro y
    have h1 := DFunLike.congr_fun heq (σ⁻¹ • y)
    simp only [MulSemiringAction.toAlgHom_apply, mul_smul, smul_inv_smul] at h1
    rw [mul_smul]
    exact h1
  have hτ1 : g * (σ ^ j)⁻¹ = 1 := by
    ext m
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 M) m
    have hc : ∀ z : 𝓞 M,
        (g * (σ ^ j)⁻¹) (algebraMap (𝓞 M) M z) = algebraMap (𝓞 M) M z :=
      fun z => congrArg ((↑) : 𝓞 M → M) (hfix z)
    rw [map_div₀, hc, hc, AlgEquiv.one_apply]
  exact mul_inv_eq_one.mp hτ1

end spectral_character_approximation.galois_l_function.euler_product_convergence.arithmetic_frobenius
