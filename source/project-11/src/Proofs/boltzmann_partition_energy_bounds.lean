import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.witt_vector_weighted_frobenius

def ratio_mod_p (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def digit_value (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def boltzmann_factor (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def card_sum_le_nq_pow_100 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, boltzmann_factor p m T ^ ratio_mod_p p α
def energy_bound_expr (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def parameter_constraints_main_result_estimates (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * energy_bound_expr m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def partition_nonzero_finite : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → card_sum_le_nq_pow_100 p m T ≠ 0 ∧ card_sum_le_nq_pow_100 p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (digit_value p α : ℝ≥0∞) * boltzmann_factor p m T ^ ratio_mod_p p α = ENNReal.ofReal μ * card_sum_le_nq_pow_100 p m T

def tail_bound : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < digit_value p α then boltzmann_factor p m T ^ ratio_mod_p p α else 0) ≤ m * boltzmann_factor p m T ^ g * card_sum_le_nq_pow_100 p m T

def cross_term_bound_witt_vector_weighted_frobenius : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < digit_value p x.2.2 then boltzmann_factor p m T ^ ratio_mod_p p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * energy_bound_expr m D i T) * card_sum_le_nq_pow_100 p m T

abbrev variable_type_a (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + digit_value p x.2.1 + digit_value p x.2.2 ≤ N * p ^ m}
abbrev main_arithmetic_geometry_results (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + digit_value p x.2.1 < (D + i) * p ^ m}
abbrev cross_term_type (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < digit_value p x.2.1}

def main_combinatorial_inequality : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → parameter_constraints_main_result_estimates q m D i N T →
  q * (∑' x : main_arithmetic_geometry_results p m D i, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) +
      ∑' x : cross_term_type p m D i, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2)) <
    ∑' x : variable_type_a p m N, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2)

def specialized_feasibility : Prop := ∀ h t : ℕ, 5 ≤ t →
  parameter_constraints_main_result_estimates 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def tail_bound_implies_cross_term_bound_witt_vector_weighted_frobenius_3 : Prop := tail_bound → cross_term_bound_witt_vector_weighted_frobenius
def main_theorem_dependency : Prop := partition_nonzero_finite → cross_term_bound_witt_vector_weighted_frobenius → main_combinatorial_inequality

end bounded_height_framework.witt_vector_weighted_frobenius
