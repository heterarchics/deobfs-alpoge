module

public import Proofs.galois_inertia_lifting
public import Proofs.prime_ideal_smul_inertia

@[expose] public section

namespace spectral_character_approximation.galois_l_function.galois_fiber_structure

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem galois_extension_frobenius_lift [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal)
    (h : Gal(L/K)) (hh : ∀ y : 𝓞 L, h • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
      Q.comap (algebraMap (𝓞 L) (𝓞 M))) :
    ∃ g : Gal(M/K), lift_to_power L g = h ∧
      ∀ z : 𝓞 M, g • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (P := Q) (p := v.asIdeal)
  set σ := arithFrobAt (𝓞 K) Gal(M/K) Q
  have hσ : IsArithFrobAt (𝓞 K) σ Q := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(M/K) Q
  have under_eq_p'' : Q.under (𝓞 K) = v.asIdeal := hQ
  have quotient_smul_eq_x : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (σ • y) =
      Ideal.Quotient.mk Q y ^ Nat.card (𝓞 K ⧸ v.asIdeal) := by
    intro y
    rw [← map_pow, Ideal.Quotient.eq, ← under_eq_p'']
    exact hσ y
  have house_pow_le_pow_house : ∀ k : ℕ, ∀ x : 𝓞 M, Ideal.Quotient.mk Q ((σ ^ k) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_smul, quotient_smul_eq_x, ih, ← pow_mul, ← pow_succ]
  have h₀ : ∀ z : 𝓞 M, (σ ^ j) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
    intro z
    rw [← Ideal.Quotient.eq, house_pow_le_pow_house, map_pow]
  have hP : (Q.comap (algebraMap (𝓞 L) (𝓞 M))).IsPrime := Ideal.IsPrime.comap _
  have hres : ∀ y : 𝓞 L, lift_to_power L (σ ^ j) • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
      Q.comap (algebraMap (𝓞 L) (𝓞 M)) := by
    intro y
    rw [Ideal.mem_comap, map_sub, restrict_commutes_with_algebra_map, map_pow]
    exact h₀ _
  obtain ⟨i, hi, hri⟩ := inertia_lifting_galois Q _ ((smul_power_iff_inertia hres).1 hh)
  refine ⟨σ ^ j * i, ?_, (smul_power_iff_inertia h₀).2 (by rwa [inv_mul_cancel_left])⟩
  rw [map_mul, hri, mul_inv_cancel_left]

end spectral_character_approximation.galois_l_function.galois_fiber_structure
