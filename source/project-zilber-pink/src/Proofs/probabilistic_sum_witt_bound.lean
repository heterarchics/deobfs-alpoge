import Proofs.power_bound_param_formulas
import Auxiliary.outer_measure_decomposition
import Auxiliary.finsupp_weight_embedding

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.witt_approximation_core
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def probabilistic_sum_bound (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, valuation_weight_filtration.lift_sum_formula (m := m) x (valuation_weight_filtration.weight_times_exponent p) (fun a => valuation_weight_filtration.spanning_communicator_condition.wt (valuation_weight_filtration.weight_value_at p i) a < l * T)
      + ∑ i : Fin n, valuation_weight_filtration.lift_sum_formula (m := m) x (valuation_weight_filtration.weight_times_exponent p) (fun a => (l + c) * T < valuation_weight_filtration.spanning_communicator_condition.wt (valuation_weight_filtration.weight_value_at p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, valuation_weight_filtration.lift_sum_formula (m := m) x (valuation_weight_filtration.weight_with_prime_power p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < valuation_weight_filtration.spanning_communicator_condition.wt (valuation_weight_filtration.rotated_exponential p i0) a))
    < valuation_weight_filtration.lift_sum_formula (n := n) (m := m) x (valuation_weight_filtration.weight_times_exponent p) (fun _ => True)

def conditional_sum_bound (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, probabilistic_sum_bound n q (b + 1 + 2 * c') (power_bound_formula b l) l
def universal_sum_bound : Prop := ∀ n q b c' : ℕ, conditional_sum_bound n q b c'

def matrix_witt_vector_bound (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, valuation_weight_filtration.bounded_pole_structure B' m (l * T) ((l + c) * T) T P

def sum_bound_implies_matrix_bound_power_sum_bounds : Prop := ∀ n q c m l : ℕ, probabilistic_sum_bound n (q + 1) c m l → matrix_witt_vector_bound n q c m l

def nonzero_polynomial_existence (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ expressible_by_small_circuit p K m r l T s

def specific_matrix_implies_polynomial_power_sum_bounds : Prop := ∀ c m l : ℕ, matrix_witt_vector_bound 2 3 c m l → nonzero_polynomial_existence (c + 2) m l

def hilbert_property_bound (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ conjugate_tau p dep K h ∈ ideal_from_bounded_degree_elements p (2 * S) Q

def alg_closed_implies_el_weighted_degree_support : Prop := ∀ S N₁ : ℕ, hilbert_property_bound S N₁ (iterate_next_n S N₁)

def local_prop : Prop := ∀ s m l κ : ℕ, nonzero_polynomial_existence s m l → hilbert_property_bound (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  height_bound_monomial_system.local_solvability_property (s + 1) l m κ

end bounded_height_framework.E.witt_approximation_core
