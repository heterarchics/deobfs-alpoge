module
public import Proofs.vojta_inequality_conjecture
public import Proofs.diophantine_height_bounds_2

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def linear_error_vojta_implies_parametrization_bound : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → linear_error_vojta_conjecture

def uniform_height_bound_implies_sublinear_vojta : Prop := uniform_height_bound_exists_diophantine_approximation_height_bounds → sublinear_error_vojta_conjecture

def abc_implies_vojta_for_number_fields : Prop := ∀ (F : Type) [Field F] [NumberField F], abc_conjecture_for_number_field F → vojta_for_field F

def linear_error_vojta_implies_three_ideal_height_bound : Prop := linear_error_vojta_conjecture → three_ideal_height_bound

def height_bound_property_valuation_height_bounds_5_3 (F : Type) [Field F] [NumberField F] (δ B : ℝ) : Prop :=
  ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * (normalized_varying_places_height y + B)

def uniform_height_bound_for_polynomial (f : ℚ[X]) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), height_bound_property_valuation_height_bounds_5_3 F δ B → vojta_inequality_for_field F f ε (B + C)

def all_separable_polys_satisfy_uniform_height_bound : Prop := ∀ f : ℚ[X], f.Separable → uniform_height_bound_for_polynomial f

def bound_sum_length {F : Type} [Field F] [NumberField F] (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def nonrational_root_count (f : ℚ[X]) : ℕ := {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.ncard

def bounded_height_lower_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ B : ℝ), 0 ≤ δ → height_bound_property_valuation_height_bounds_5_3 F δ B → -log 2 ≤ B

def finite_height_le_height : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → bound_sum_length y ≤ ht y

def height_of_rational_function_bounded : Prop :=
  ∀ p q : ℚ[X], IsCoprime p q → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤ c

def sum_log_norms_le_log_n : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), n ≠ 0 →
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (n : 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n

def divisor_height_bound_transfer : Prop :=
  ∀ f g : ℚ[X], f ≠ 0 → g ∣ f → ∀ ε : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    -log 2 ≤ B → vojta_inequality_for_field F f ε B → vojta_inequality_for_field F g ε (B + C)

def distinct_products_same_degree : Prop :=
  ∀ l : Finset ℚ, 2 ≤ l.card → ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1

def split_polynomials_height_property : Prop :=
  ∀ (c : ℚ) (l : Finset ℚ), c ≠ 0 → uniform_height_bound_for_polynomial (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))

def composition_factorization : Prop :=
  ∀ p g : ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G : ℚ[X], g.comp p = derivative p * G ∧ G.Separable ∧ ∃ N : ℕ, g.comp p ∣ G ^ N

def property_transfer_to_composition_factor : Prop :=
  ∀ p g G : ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p * G → G ≠ 0 → (∃ N : ℕ, g.comp p ∣ G ^ N) →
    uniform_height_bound_for_polynomial g → uniform_height_bound_for_polynomial G

def zero_irrational_roots_implies_split : Prop :=
  ∀ f : ℚ[X], f.Separable → nonrational_root_count f = 0 →
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)

def inductive_step_decomposition_valuation_height_bounds_5 : Prop :=
  ∀ f : ℚ[X], f.Separable → 0 < nonrational_root_count f → ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    nonrational_root_count g < nonrational_root_count f ∧ g.comp p = derivative p * G ∧ G ≠ 0 ∧
    (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G

def main_conjecture_chain_one_valuation_height_bounds_5 : Prop :=
  finite_height_le_height → height_of_rational_function_bounded → sum_log_norms_le_log_n → bounded_height_lower_bound → distinct_products_same_degree → split_polynomials_height_property

def main_conjecture_chain_two_valuation_height_bounds_5 : Prop := finite_height_le_height → height_of_rational_function_bounded → sum_log_norms_le_log_n → divisor_height_bound_transfer

def conjecture_implication_chain_4 : Prop :=
  finite_height_le_height → height_of_rational_function_bounded → sum_log_norms_le_log_n → bounded_height_lower_bound → property_transfer_to_composition_factor

def conjecture_implication_chain_3 : Prop := composition_factorization → inductive_step_decomposition_valuation_height_bounds_5

def conjecture_implication_chain_2 : Prop :=
  bounded_height_lower_bound → divisor_height_bound_transfer → split_polynomials_height_property → property_transfer_to_composition_factor → zero_irrational_roots_implies_split → inductive_step_decomposition_valuation_height_bounds_5 → all_separable_polys_satisfy_uniform_height_bound

def conjecture_implication_chain_5 : Prop := all_separable_polys_satisfy_uniform_height_bound → linear_error_vojta_implies_parametrization_bound

def conjecture_implication_chain : Prop := all_separable_polys_satisfy_uniform_height_bound → uniform_height_bound_implies_sublinear_vojta

def conjecture : Prop := all_separable_polys_satisfy_uniform_height_bound → abc_implies_vojta_for_number_fields

def squarefree_2 (m : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m

def largest_prime_factor (m : ℕ) : ℕ := m.primeFactors.sup id

def count_simple_roots (f : ℤ[X]) : ℕ :=
  {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard

def coprime_value_lower_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    homogenized_polynomial_value f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - ε) ≤ (radical_diophantine_approximation_height_bounds (homogenized_polynomial_value f a b).natAbs : ℝ)

def polynomial_value_lower_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (radical_diophantine_approximation_height_bounds (f.eval n).natAbs : ℝ)

def largest_prime_factor_log_lower_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℤ,
    (N : ℤ) ≤ |n| → c * log |(n : ℝ)| ≤ (largest_prime_factor (f.eval n).natAbs : ℝ)

def squarefree_values_finite : Prop :=
  ∀ f : ℤ[X], 3 ≤ count_simple_roots f → {n : ℤ | f.eval n ≠ 0 ∧ squarefree_2 (f.eval n)}.Finite

def five_term_squarefree_finite : Prop :=
  {q : ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k : ℕ, k < 5 → q.1 + k * q.2 ≠ 0 ∧ squarefree_2 (q.1 + k * q.2)}.Finite

def irrational_diophantine_exponent : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a : ℤ) (b : ℕ), 0 < b →
    c / (b : ℝ) ^ (2 + ε) ≤ |α - a / b|

def number_field_valuation_finiteness (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℚ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    {x : F | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))}.Finite

def geometric_series_equality (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def finite_geometric_series_solutions : Prop := {t : ℕ × ℕ × ℕ × ℕ | geometric_series_equality t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite

def three_ideal_height_bound_implies_coprime_value_lower_bound : Prop := three_ideal_height_bound → coprime_value_lower_bound

def three_ideal_height_bound_implies_polynomial_value_lower_bound : Prop := three_ideal_height_bound → polynomial_value_lower_bound

def polynomial_value_lower_bound_implies_largest_prime_factor_log_lower_bound : Prop := polynomial_value_lower_bound → largest_prime_factor_log_lower_bound

def three_ideal_height_bound_implies_squarefree_values_finite : Prop := three_ideal_height_bound → squarefree_values_finite

def three_ideal_height_bound_implies_five_term_squarefree_finite : Prop := three_ideal_height_bound → five_term_squarefree_finite

def three_ideal_height_bound_implies_irrational_diophantine_exponent : Prop := three_ideal_height_bound → irrational_diophantine_exponent

def vojta_implies_valuation_finiteness_for_number_fields : Prop := ∀ (F : Type) [Field F] [NumberField F], vojta_for_field F → number_field_valuation_finiteness F

def abc_and_squarefree_imply_finite_geometric_solutions : Prop := full_assumptions_bundle_extended → squarefree_values_finite → finite_geometric_series_solutions

end valuation_height_bounds_3
