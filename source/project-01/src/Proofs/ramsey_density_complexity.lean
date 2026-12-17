import Proofs.tower_exp_approximation
import Proofs.iterated_power_growth_bound
import Proofs.ramsey_complexity_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.bounded_computable_fn
open E entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions MvPolynomial number_field_data
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)

def single_type_ramsey_bound (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : problem_data) (a : ℕ), T.problem_valid → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → prime_extraction_property_approximation_framework T (F a T.k) (F a T.k)

def multi_type_ramsey_bound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def main_implication_final : Prop := ∀ F, single_type_ramsey_bound F → multi_type_ramsey_bound multivariate_polynomial_vanishing_approximation_framework (bounding_function_f F)

def preserves_multisorted_complexity_diophantine_complexity_bounds : Prop := ∀ F, multi_type_ramsey_bound multivariate_polynomial_vanishing_approximation_framework F → multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 (aux_func_b F)

def implication_prop_d : Prop := ∀ B, multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 B → ∀ d t : ℕ, diophantine_approximation_height_bounds.tale_point_data d (1 / (t + 1)) (complexity_bound_with_B B d t)

def hydra_growth_complexity_bounds : Prop :=
  ∀ d t : ℕ, specialized_function d t < diophantine_approximation_height_bounds.is_scalar_tower_map 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def diophantine_approximation_prop_growth_bounds_diophantine : Prop := ∀ n A x : ℕ, A < diophantine_approximation_height_bounds.is_scalar_tower_map 3 x → diophantine_approximation_height_bounds.tale_point_data 1 (1 / (n + 1)) A →
  diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.is_scalar_tower_map 4 (x + 1) : ℕ)

end bounded_height_framework_2.bounded_computable_fn
