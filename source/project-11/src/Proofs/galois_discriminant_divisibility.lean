import Proofs.number_field_discriminant_count_2
import Mathlib.RingTheory.DedekindDomain.AdicValuation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
open malle_conjecture_number_field_counting NumberField Module IsDedekindDomain

open Classical in
def galois_ramification_defect (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L)
      (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def valuation_fixed_by_galois_galois_discriminant_divisibility {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def is_l_th_power_locally {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z =
      w.valuation K y ^ l

def discr_divides_m_power : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def inertia_group_valuation : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, valuation_fixed_by_galois_galois_discriminant_divisibility w σ ∧ galois_ramification_defect K σ ≠ 0

def galois_prime_discr_divisibility : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    valuation_fixed_by_galois_galois_discriminant_divisibility w σ → (p : ℤ) ^ galois_ramification_defect K σ ∣ discr K

def discr_bound_via_index : Prop := ∀ (K : finite_dim_number_field) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def derivative_minpoly_valuation : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z →
    IntermediateField.adjoin K {θ} = ⊤ → is_l_th_power_locally m l z → p.Prime → (p : ℤ) ∣ discr M →
        p ∣ l * m ∨ (p : ℤ) ∣ discr K

def root_ratio_bound : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M]
    [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def normal_closure_fundamentals : Prop := inertia_group_valuation → galois_prime_discr_divisibility → discr_bound_via_index

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
