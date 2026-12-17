import Proofs.diophantine_complexity_bounds_2
import Proofs.admissible_prime_approximation
import Proofs.iterated_power_growth_bound
import Proofs.base_case_lift_transfer
import Proofs.cell_measurable_lattice
import Proofs.graded_clifford_algebra_axioms
import Proofs.twisted_weight_transference
import Proofs.graded_module_morphism
import Proofs.eta_inequality_chain
import Proofs.sieve_inequality_chain
import Proofs.prime_zeta_bound
import Proofs.prime_power_sieve_bound
import Proofs.polynomial_sieve_inequality
import Proofs.nat_param_bounds
import Proofs.schanuel_constants_monotone
import Proofs.hilbert_auxiliary_bounds

namespace bounded_height_framework.adelic_transcendence_setup
open E
def bounding_function_s (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def param_squared_expression (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def linear_index (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ linear_index j
def scaled_j (j : ℕ) : ℕ := 600 * j
def stdBasis_2 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def composite_bound_a (j : ℕ) : ℕ := 10 * stdBasis_2 j * (2 * linear_index j + 5)
def composite_bound_b (j : ℕ) : ℕ := 2 * composite_bound_a j + 77 * stdBasis_2 j
def size (j : ℕ) : ℕ := auxiliary_degree_bound_diophantine_complexity_bounds (scaled_j j) (composite_bound_b j) (weighted_degree_support.bound_r_m_N 2 (depth j) (composite_bound_b j))
def eval_with_offset (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * scaled_j j + 5) 2 (depth j + 1) (size j) + 2
end bounded_height_framework.adelic_transcendence_setup

noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open E entropy_decomposition_determinant

def multisorted_complexity_property (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def preserves_multisorted_complexity_diophantine_complexity_bounds : Prop := ∀ F, multisorted_complexity_property prime_existence_property_approximation_framework F → multisorted_complexity_property witt_vector_submodule_bounds (param_squared_expression F)

def logarithmic_bound_predicate : Prop := ∀ h t : ℕ, 1000 ≤ t →
  witt_vector_weighted_frobenius.parameter_constraints_main_result_estimates 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def conjunction_of_bounds : Prop := ∀ j : ℕ, 2 ≤ j → orbit_growth_height_bounds j (scaled_j j) (depth j) (composite_bound_a j) (composite_bound_b j) ∧ 1000 ≤ stdBasis_2 j ∧
  3 * scaled_j j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def main_hypothesis_bundle_implication_diophantine_complexity_bounds : Prop := logarithmic_bound_predicate → conjunction_of_bounds → main_conjecture_statement_diophantine_complexity_bounds → main_implication_statement_diophantine_complexity_bounds →
  ∀ B, multisorted_complexity_property witt_vector_submodule_bounds B → ∀ j, 2 ≤ j → log_product_lower_bound_diophantine_complexity_bounds j (eval_with_offset B j)
def size_exponential_bound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def diophantine_approximation_property_diophantine_complexity_bounds_2 : Prop := ∀ n B x : ℕ, B ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 x → log_product_lower_bound_diophantine_complexity_bounds (n + 2) B →
  diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (x + 1) : ℕ)
def log_inequality_bound_diophantine_complexity_bounds (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def main_implication_log_bound : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 (A * j + C), log_product_lower_bound_diophantine_complexity_bounds j B) →
  log_inequality_bound_diophantine_complexity_bounds A (A + C + 1 : ℕ)

end bounded_height_framework.adelic_transcendence_setup
