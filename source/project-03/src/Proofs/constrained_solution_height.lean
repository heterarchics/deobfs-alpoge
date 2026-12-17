module
public import Proofs.height_bound_conjecture_5
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3

open NumberField Height IsDedekindDomain Real Module diophantine_approximation_height_bounds hensel_lift_transcendence

namespace absolute_value_height_bounds

section derivation_extension_lattice_reduction

variable {F : Type} [Field F] [NumberField F]

def unit_outside_set (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v, v ∉ S → v.valuation F x = 1

def indicator_weighted_abs_norm (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def constrained_solution_set_absolute_value_height_bounds {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) :
    Set (Fin n → F) :=
  {x | (∀ i, unit_outside_set S (x i)) ∧ ∑ i, a i * x i = 1 ∧ nonvanishing_partial_sums_height_bound_conjecture_chain_2 fun i => a i * x i}

open scoped Classical in
def bad_primes_of_element {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (t : Fin n → F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.filter fun v => ∃ i, v.valuation F (t i) ≠ 1

def outside_set_log_norm_sum {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S ∧ ∃ i, v.valuation F (a i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def bounded_constrained_solution_set {n : ℕ} (symmetric_positive_definite_imaginary : Finset (HeightOneSpectrum (𝓞 F))) (V κ : ℝ) :
    Set (Fin n → F) :=
  {t | (∀ i, unit_outside_set symmetric_positive_definite_imaginary (t i)) ∧ ∑ i, t i = 1 ∧ V ≤ log_height_with_unit t ∧ log_height_with_unit t ≤ κ * V}

end derivation_extension_lattice_reduction

def bounded_linear_annihilator {K : Type} [Field K] {n : ℕ} (T : Set (Fin n → K)) (B : ℕ) : Prop :=
  ∃ γ : Fin B → Fin n → K, (∀ j, γ j ≠ 0) ∧ ∀ t ∈ T, ∃ j, ∑ i, γ j i * t i = 0

def gaussian_int_norm_fiber (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter fun z => z.norm = m

def minimal_nonempty_zero_sum_subset {ι R : Type} [AddCommMonoid R] (x : ι → R) (b : Finset ι) : Prop :=
  b.Nonempty ∧ ∑ i ∈ b, x i = 0 ∧ ∀ c ⊂ b, c.Nonempty → ∑ i ∈ c, x i ≠ 0

def fixed_point_free_involution {R : Type} [AddCommGroup R] {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ ∀ i, x (σ i) = -x i

open scoped Classical in
def zero_sum_non_involution_tuples (l m : ℕ) : Finset (Fin (2 * l) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussian_int_norm_fiber m).filter fun x => ∑ j, x j = 0 ∧ ¬ fixed_point_free_involution x

def count_prime_factors_congruent_1_mod_4 (m : ℕ) : ℕ := (m.primeFactors.filter fun p => p % 4 = 1).card

open scoped Classical in
def gaussian_int_tuples_with_fixed_first_and_partition (k m : ℕ) (z : GaussianInt) : Finset (Fin (k + 1) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussian_int_norm_fiber m).filter fun x => x 0 = z ∧ minimal_nonempty_zero_sum_subset x .univ

open scoped Classical in
def gaussian_int_tuples_satisfying_partition_parts {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ) :
    Finset (Fin r → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussian_int_norm_fiber m).filter fun x => ∀ b ∈ P.parts, minimal_nonempty_zero_sum_subset x b

def bounded_spectrum_counting_property (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ) : Prop :=
  ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (constrained_solution_set_absolute_value_height_bounds S a).Finite ∧ ((constrained_solution_set_absolute_value_height_bounds S a).ncard : ℝ) ≤ C * (1 + η) ^ S.card

end absolute_value_height_bounds

open absolute_value_height_bounds

def uniform_spectrum_counting_conjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∀ η > (0 : ℝ), ∃ C : ℝ, bounded_spectrum_counting_property F n η C

def cardinality_bound_conjecture_valuation_height_bounds_5 : Prop :=
  ∀ (l : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ m : ℕ,
    ((zero_sum_non_involution_tuples l m).card : ℝ) ≤ C * ((gaussian_int_norm_fiber m).card : ℝ) ^ ((l : ℝ) - 2 + e)

def hypothesis_implies_spectrum_counting : Prop := uniform_linear_growth_bound → uniform_spectrum_counting_conjecture

def hypothesis_implies_cardinality_bound : Prop := uniform_linear_growth_bound → cardinality_bound_conjecture_valuation_height_bounds_5

namespace absolute_value_height_bounds

def bounded_fiber_counting_property : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (κ : ℝ), ∃ B : ℕ,
    ∀ (V : ℝ) (symmetric_positive_definite_imaginary : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ V → indicator_weighted_abs_norm symmetric_positive_definite_imaginary ≤ κ * V →
      bounded_linear_annihilator (bounded_constrained_solution_set (n := n) symmetric_positive_definite_imaginary V κ) B

def hypothesis_implies_fiber_bound : Prop := uniform_linear_growth_bound → bounded_fiber_counting_property

def weighted_set_covering_lemma : Prop :=
  ∀ β > (0 : ℝ), ∀ (ι α : Type) (S : Finset ι) (ω : ι → ℝ), (∀ i ∈ S, 0 < ω i) →
    ∀ T : α → Finset ι, (∀ x, T x ⊆ S) →
      ∃ (m : ℕ) (approximation_step_frobenius_approximation_convergence : α → Fin m) (V : Fin m → ℝ) (U : Fin m → Finset ι),
        m ≤ 1 + S.card ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * S.card⌋₊ + 1), S.card.choose j ∧
        ∀ j, 0 ≤ V j ∧ ∑ i ∈ U j, ω i ≤ (2 + 1 / β) * V j ∧
          ∀ x, approximation_step_frobenius_approximation_convergence x = j → V j ≤ ∑ i ∈ T x, ω i ∧ T x ⊆ U j

def binomial_sum_exponential_bound : Prop :=
  ∀ η > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, ∀ s : ℕ,
    ((1 + s ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * s⌋₊ + 1), s.choose j : ℕ) : ℝ) ≤ C * (1 + η) ^ s

def height_product_inequality_absolute_value_height_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    arithmetic_height_sum t ≤ 2 * n * log_height_with_unit t

def height_multiplicative_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a x : Fin n → F)
    (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ i, a i ≠ 0) → (∀ i, unit_outside_set S (x i)) →
      arithmetic_height_sum (fun i => a i * x i) =
        outside_set_log_norm_sum S a + indicator_weighted_abs_norm (bad_primes_of_element S fun i => a i * x i)

def bounded_height_set_is_finite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | log_height_with_unit t ≤ H}.Finite

def fiber_counting_bound_for_n_ge_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n → ∀ β > (0 : ℝ), ∃ B : ℕ,
    ∀ (a : Fin n → F) (S U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℝ), 0 ≤ V →
      indicator_weighted_abs_norm U ≤ (2 + 1 / β) * V →
      bounded_linear_annihilator {x | x ∈ constrained_solution_set_absolute_value_height_bounds S a ∧
        V ≤ indicator_weighted_abs_norm (bad_primes_of_element S fun i => a i * x i) ∧
        bad_primes_of_element S (fun i => a i * x i) ⊆ U} B

def main_implication_chain_one_absolute_value_height_bounds : Prop :=
  height_bound_conjecture_valuation_height_bounds_5_2 → bounded_fiber_counting_property → height_product_inequality_absolute_value_height_bounds → height_multiplicative_decomposition → bounded_height_set_is_finite → fiber_counting_bound_for_n_ge_2

def finite_hyperplane_count_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ), 0 < η →
    (∀ k < n, bounded_spectrum_counting_property F k η C) →
    ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))) (γ : Fin n → F), γ ≠ 0 →
      {x | x ∈ constrained_solution_set_absolute_value_height_bounds S a ∧ ∑ i, γ i * x i = 0}.Finite ∧
        (({x | x ∈ constrained_solution_set_absolute_value_height_bounds S a ∧ ∑ i, γ i * x i = 0}.ncard : ℕ) : ℝ) ≤
          2 ^ n * n * C ^ 2 * (1 + η) ^ (2 * S.card)

def main_implication_chain_two_absolute_value_height_bounds : Prop :=
  fiber_counting_bound_for_n_ge_2 → weighted_set_covering_lemma → binomial_sum_exponential_bound → finite_hyperplane_count_bound → uniform_spectrum_counting_conjecture

def zero_sum_partition_property : Prop :=
  ∀ (R : Type) [AddCommGroup R] (r : ℕ) (x : Fin r → R), ∑ i, x i = 0 →
    ∃ P : Finpartition (Finset.univ : Finset (Fin r)), ∀ b ∈ P.parts, minimal_nonempty_zero_sum_subset x b

def odd_card_gaussian_int_sum_nonzero : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (ι : Type) (b : Finset ι) (x : ι → GaussianInt),
    (∀ i ∈ b, (x i).norm = m) → Odd b.card → ∑ i ∈ b, x i ≠ 0

def four_equal_norm_gaussian_ints_not_partitionable : Prop :=
  ∀ (m : ℕ) (ι : Type) (b : Finset ι) (x : ι → GaussianInt), (∀ i ∈ b, (x i).norm = m) →
    b.card = 4 → ¬ minimal_nonempty_zero_sum_subset x b

def exponential_lower_bound_on_gaussian_norm_fiber : Prop :=
  ∀ m : ℕ, 0 < m → (gaussian_int_norm_fiber m).Nonempty → 2 ^ count_prime_factors_congruent_1_mod_4 m ≤ (gaussian_int_norm_fiber m).card

def rat_approximation_via_height_one_spectrum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : GaussianInt →+* K) (m : ℕ), 0 < m →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ finrank ℚ K * count_prime_factors_congruent_1_mod_4 m ∧
      ∀ z ∈ gaussian_int_norm_fiber m, ∀ w ∈ gaussian_int_norm_fiber m, unit_outside_set S (φ z / φ w)

def polynomial_growth_bound_on_partition_tuples : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ (m : ℕ) (z : GaussianInt),
    ((gaussian_int_tuples_with_fixed_first_and_partition k m z).card : ℝ) ≤ C * ((gaussian_int_norm_fiber m).card : ℝ) ^ e

def main_implication_chain_three_absolute_value_height_bounds : Prop := uniform_spectrum_counting_conjecture → exponential_lower_bound_on_gaussian_norm_fiber → rat_approximation_via_height_one_spectrum → polynomial_growth_bound_on_partition_tuples

def partition_fiber_growth_bound : Prop :=
  ∀ (r : ℕ) (e : ℝ), 0 < r → 0 < e → ∃ C : ℝ,
    ∀ (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ),
      ((gaussian_int_tuples_satisfying_partition_parts P m).card : ℝ) ≤ C * ((gaussian_int_norm_fiber m).card : ℝ) ^ ((P.parts.card : ℝ) + e)

def main_implication_chain_4_absolute_value_height_bounds : Prop := polynomial_growth_bound_on_partition_tuples → partition_fiber_growth_bound

def main_implication_chain_5_absolute_value_height_bounds : Prop :=
  zero_sum_partition_property → odd_card_gaussian_int_sum_nonzero → four_equal_norm_gaussian_ints_not_partitionable → partition_fiber_growth_bound →
    cardinality_bound_conjecture_valuation_height_bounds_5

end absolute_value_height_bounds

end valuation_height_bounds_3
