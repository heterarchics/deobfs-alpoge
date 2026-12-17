import Proofs.polynomial_valuation_dichotomy

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial IntermediateField

section jacobian_height_bound
def radical_of_natural_number (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def homogeneous_polynomial_height_bound_conjecture : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, MvPolynomial.X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → MvPolynomial.eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (radical_of_natural_number (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
def homogenized_polynomial_value (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)
def three_ideal_height_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * homogenized_polynomial_value f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (radical_of_natural_number (b * homogenized_polynomial_value f a b).natAbs : ℝ)
end jacobian_height_bound

def good_four_tuple {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

def odd_good_tuple_finiteness_conjecture : Prop := {s : Fin 4 → ℤ | good_four_tuple s ∧ Finset.univ.gcd s = 1 ∧ (∀ i, Odd (s i)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def coprime_good_tuple_finiteness_conjecture : Prop := {s : Fin 4 → ℤ | ∑ i, s i = 0 ∧ (∀ i j, i ≠ j → IsCoprime (s i) (s j)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def finite_solution_set_conjecture : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | good_four_tuple s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∀ i j, k i = 8 → k j = 8 → i = j) ∨ ∀ i, Odd (s i))}.Finite

def Cone (T : Fin 4 → Set ℕ) : Prop := ∀ i, 0 ∈ T i ∧ ∀ n ∈ T i, (n = 0 ∨ 7 ≤ n) ∧ ∀ e, e * n ∈ T i
def parameter_size_constraints_complexity_degree_bounds (M : ℕ) (T : Fin 4 → Set ℕ) : Set (Fin 4 → ℤ) := {s | good_four_tuple s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → padicValInt l (s i) ∈ T i}
def perm_preserves_agreement_sets {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (S : Set (Fin 4 → ℤ)) : Prop :=
  good_four_tuple u ∧ u 0 = 1 ∧ {r : Fin 4 → ℚ | (∃ s ∈ S, r = fun i => (s i : ℚ) / s 0) ∧
    ∃ O ∈ upper_range_set ℚ L, ∀ i, O.valuation (u i - algebraMap ℚ L (r i)) < 1}.Infinite
def bounded_support_step {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (T : Fin 4 → Set ℕ) : Prop :=
  ∀ v : Valuation L Γ, theory_with_continuous_lub ℚ v → ∀ i, (to_fin_conversion v u i).toNat ∈ T i
def elliptic_curve_implication (Q : ∀ {L : Type} [Field L] [Algebra ℚ L], (Fin 4 → L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (f : ℚ[X]) (t y : L) (u : Fin 4 → L), Squarefree f → f.natDegree = 3 →
    symmetry_extension f t y → Q u

def bounded_exponent_consequence : Prop := elliptic_curve_implication fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i ∧ k i ≤ 14) →
  (∀ i j, k i = 8 → k j = 8 → i = j) → (1 : ℚ) / 2 ≤ ∑ i, 1 / (k i : ℚ) →
  bounded_support_step u (fun i => {n | k i ∣ n}) → ¬ perm_preserves_agreement_sets u Set.univ
def odd_coordinate_consequence : Prop := elliptic_curve_implication fun u => bounded_support_step u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ perm_preserves_agreement_sets u {s | ∀ i, Odd (s i)}
def small_reciprocal_consequence : Prop := elliptic_curve_implication fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i) → ∑ i, 1 / (k i : ℚ) < 1 / 2 →
  bounded_support_step u (fun i => {n | n = 0 ∨ k i ≤ n}) → ¬ perm_preserves_agreement_sets u Set.univ

def integral_data : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (S : Set (Fin 4 → ℤ)), M ≠ 0 → Cone T → S ⊆ parameter_size_constraints_complexity_degree_bounds M T →
  S.Infinite → ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (u : Fin 4 → L), order_ge_submodule ℚ L ∧ perm_preserves_agreement_sets u S
def non_approximation_full_field : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (L : Type) [Field L] [Algebra ℚ L] (t : L) (u : Fin 4 → L),
  M ≠ 0 → Cone T → ℚ⟮t⟯ = ⊤ → ¬ perm_preserves_agreement_sets u (parameter_size_constraints_complexity_degree_bounds M T)
def l_function_analytic : Prop := elliptic_curve_implication fun u => ∀ (M : ℕ) (T : Fin 4 → Set ℕ), M ≠ 0 → Cone T → perm_preserves_agreement_sets u (parameter_size_constraints_complexity_degree_bounds M T) →
  bounded_support_step u T

def main_implication_chain_1_valuation_dichotomy_main_2 : Prop := homogeneous_polynomial_height_bound_conjecture → uniform_bound_on_approximation_valuations → bounded_valuations_implies_structure_valuation_derivation_framework → integral_data
def main_implication_chain_2_valuation_dichotomy_main_2 : Prop := three_ideal_height_bound → polynomial_bound_char_zero → non_approximation_full_field
def main_implication_chain_3_valuation_dichotomy_main_2 : Prop := three_ideal_height_bound → l_function_analytic
def main_implication_chain_4_valuation_dichotomy_main_2 : Prop := main_conjunction_prop_valuation_dichotomy_main → no_odd_reciprocal_divisibility → bounded_exponent_consequence
def main_implication_chain_5_valuation_dichotomy_main : Prop := main_conjunction_prop_valuation_dichotomy_main → finite_nonunit_valuations_valuation_derivation_framework → no_valuation_approximation → odd_coordinate_consequence
def prop_implication_a_valuation_dichotomy_main : Prop := main_conjunction_prop_valuation_dichotomy_main → small_reciprocal_consequence
def prop_conjunction_of_four_hypotheses : Prop := integral_data → non_approximation_full_field → l_function_analytic → odd_coordinate_consequence → odd_good_tuple_finiteness_conjecture ∧ coprime_good_tuple_finiteness_conjecture
def implies_main_finiteness_field_height_bounds_2 : Prop := integral_data → non_approximation_full_field → l_function_analytic → odd_coordinate_consequence → bounded_exponent_consequence → small_reciprocal_consequence → finite_solution_set_conjecture

end bounded_height_framework.valuation_dichotomy_main
