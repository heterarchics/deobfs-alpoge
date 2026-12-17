import Proofs.radical_tuple_finiteness
import Proofs.valuation_dichotomy_expressions

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

def normalization_structure : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | good_four_tuple s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def power_form_finiteness : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | good_four_tuple s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite

def two_seven_power_divisibility_exclusion : Prop := elliptic_curve_implication fun u => bounded_support_step u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ perm_preserves_agreement_sets u {s | good_four_tuple s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def even_odd_cone_membership : Prop := elliptic_curve_implication fun u => ∀ T, Cone T → bounded_support_step u T →
  perm_preserves_agreement_sets u {s | good_four_tuple s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i

def combined_finiteness_implication : Prop := main_conjunction_prop_valuation_dichotomy_main → def_main_statement_7 → two_seven_power_divisibility_exclusion
def implication_chain_a_valuation_dichotomy_main : Prop := main_conjunction_prop_valuation_dichotomy_main → def_main_statement_1 → even_odd_cone_membership
def implication_chain_b_valuation_dichotomy_main : Prop := integral_data → non_approximation_full_field → l_function_analytic → odd_coordinate_consequence → two_seven_power_divisibility_exclusion → normalization_structure
def implication_chain_c_valuation_dichotomy_main : Prop := integral_data → non_approximation_full_field → l_function_analytic → odd_coordinate_consequence → even_odd_cone_membership → normalization_structure → power_form_finiteness

end bounded_height_framework.valuation_dichotomy_main
