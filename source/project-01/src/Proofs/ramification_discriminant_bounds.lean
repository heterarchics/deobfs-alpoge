module
public import Proofs.number_field_discriminant_count
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace malle_conjecture_number_field_counting.forward_invariant_set_structure
open NumberField Module IsDedekindDomain

open Classical in
def ramification_index_sum_ramification_discriminant_malle_implications (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L) (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def valuation_fixed_by_automorphism {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def is_l_th_power_at_valuations {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z = w.valuation K y ^ l

def discr_divides_m_power : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def inertia_group_valuation : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, valuation_fixed_by_automorphism w σ ∧ ramification_index_sum_ramification_discriminant_malle_implications K σ ≠ 0

def frobenius_reduction_discriminant : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal → valuation_fixed_by_automorphism w σ →
    (p : ℤ) ^ ramification_index_sum_ramification_discriminant_malle_implications K σ ∣ discr K

def discr_bound_via_index : Prop := ∀ (K : finite_dim_number_field) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def derivative_minpoly_valuation : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z → IntermediateField.adjoin K {θ} = ⊤ →
    is_l_th_power_at_valuations m l z → p.Prime → (p : ℤ) ∣ discr M → p ∣ l * m ∨ (p : ℤ) ∣ discr K

def root_counting_bounds : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def subpolynomial_card_bound : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ is_l_th_power_at_valuations m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C * (m : ℝ) ^ ε

def discriminant_prime_bound : Prop := discr_divides_m_power → recursive_exponential_cardinality → malle_conjecture_divisibility
def bounded_ramification_sets : Prop := malle_conjecture_divisibility → malle_conjecture_fixed_discriminant ∧ number_field_discriminant_sets
def normal_closure_fundamentals : Prop := inertia_group_valuation → frobenius_reduction_discriminant → discr_bound_via_index
def radical_divisibility_bounds : Prop := discr_bound_via_index → malle_conjecture_divisibility → malle_conjecture_index_bounded
def adjoin_simple_root : Prop := derivative_minpoly_valuation → root_counting_bounds → malle_conjecture_divisibility → subpolynomial_card_bound
def class_group_torsion_generators : Prop := subpolynomial_card_bound → class_group_torsion_bound_malle_conjecture_number_field_counting_2

theorem main_composite_bound (core : recursive_exponential_cardinality) (dvd : discr_divides_m_power) (existence_of_bilinear_forms : inertia_group_valuation) (le : frobenius_reduction_discriminant) (root : derivative_minpoly_valuation)
    (roots : root_counting_bounds) (exists_prime_set_bounding_discriminant : discriminant_prime_bound) (multiplicity : bounded_ramification_sets) (index : normal_closure_fundamentals)
    (h_radical_bounds : radical_divisibility_bounds) (classes : adjoin_simple_root) (torsion : class_group_torsion_generators) :
    malle_conjecture_divisibility ∧ malle_conjecture_fixed_discriminant ∧ number_field_discriminant_sets ∧ malle_conjecture_index_bounded ∧ class_group_torsion_bound_malle_conjecture_number_field_counting_2 :=
  have h := exists_prime_set_bounding_discriminant dvd core
  ⟨h, (multiplicity h).1, (multiplicity h).2, h_radical_bounds (index existence_of_bilinear_forms le) h, torsion (classes root roots h)⟩

end malle_conjecture_number_field_counting.forward_invariant_set_structure
