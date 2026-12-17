import Proofs.diophantine_height_bounds_3
import Proofs.eighth_power_conjecture_variants

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

def gcd_one_power_bound (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, good_four_tuple s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * radical_of_product s ^ (2 * quadratic_growth_bound_diophantine_approximation_framework_3 ((e 3 + 3) ^ 3))
def power_coprime_bound (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → good_four_tuple (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * quadratic_growth_bound_diophantine_approximation_framework_3 ((e 3 + 3) ^ 3) + 1)

def no_rational_independent_solution : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), good_four_tuple u →
  ¬ valuation_derivation_core.eighth_power_decomposition fun i => (u i : R)
def auxiliary_decomposition_data_height_bound_specialization : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), transcendental_degree_one_with_rational_algebraic K F → derivation_kernel_condition D → (∀ i, u i ≠ 0) → u 0 = 1 →
  valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => 8 ∣ e) → theory_with_continuous_lub K v → (∃ t, valuation_int_part (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), transcendental_degree_one_with_rational_algebraic K L ∧ kaehler_differential_rank K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ upper_range_set K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def squarefree_cubic_nonvanishing : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → modular_axioms_implications Ψ a b d L x y → Squarefree p → p.natDegree = 3 → symmetry_extension p t z →
  ¬ bounded_support_step (linear_2 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def frame_property_diophantine_approximation_framework_3 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  singular_point_implication n Ψ c f → modular_axioms_implications Ψ a b d L x y → bounded_family_operations Ψ c f x y

def main_hypothesis_conjunction_diophantine_approximation_framework_3 : Prop := padic_logarithm_existence_derivation_valuation_complex_2 → auxiliary_structure_system_frame → cubic_discriminant_nonzero_implies_property → norm_le_one_case → norm_gt_one_case → derivation_valuation_transfer_valuation_dichotomy_main → cubic_polynomial_nonvanishing_diophantine_approximation_framework_3 → def_main_statement_1 → auxiliary_decomposition_data_height_bound_specialization →
  bounded_valuations_implies_structure_valuation_derivation_framework → valuation_derivation_core.conjecture_variant_padic → valuation_family_main_theorem.wronskian_linear_combination → valuation_family_main_theorem.derivation_valuation_existence_valuation_family_main_theorem → valuation_derivation_core.conjecture_variant_1 → no_rational_independent_solution → squarefree_cubic_nonvanishing
def polynomial_bound_char_zero_implication : Prop := polynomial_bound_char_zero → bounded_valuations_implies_structure_valuation_derivation_framework → squarefree_cubic_nonvanishing → frame_property_diophantine_approximation_framework_3
def main_implication_with_many_hypotheses_full : Prop := ∀ e K G ρ, auxiliary_integer_sum_zero_bound e K → polynomial_root_bound_property ρ → height_aeval_bounds G → root_implies_frame → existence_of_solution_field_height_bounds → frame_coefficient_field_solution →
  frame_property_diophantine_approximation_framework_3 → analytic_inequality_bounds → descent_to_number_field → height_bound_from_system → simultaneous_height_bounds → gcd_one_power_bound e K G ρ ∧ power_coprime_bound e K G ρ

end bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
