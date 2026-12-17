import Proofs.witt_vector_factorization

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

def q_t_bound (q t : ℕ) : ℕ := 6 * q * (t + 1)
def s_q_t_bound (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def composite_natural_number_function (s m κ d q t : ℕ) : ℕ := global_bound_constant d q (q_t_bound q t) s (s_q_t_bound s q t) m κ

def piecewise_weight_function (q r : ℕ) (h o A J : ℝ) (w : move_type r → ℝ) (x : move_type r) : ℝ :=
  if x = move_type.index_zero_index_type_constructors_3 ∨ x = move_type.index_one_index_type_constructors_3 then (h + o) / J
  else if x = move_type.beta then (q * h - A + o) / (r * J)
  else if x = move_type.index_type_constructor then (A + o) / J else w x

def scaling_factor_expression (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * bound_q_m q m + 9 * d * q) * h

def main_bound_prop_j0_height_bound_framework_4_3 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : move_type (q_t_bound q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ recursive_sequence_definition d q (q_t_bound q t) s (s_q_t_bound s q t) m κ
        (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) 0 ∧
    recursive_sequence_definition d q (q_t_bound q t) s (s_q_t_bound s q t) m κ
        (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) 0 +
        1 / (composite_natural_number_function s m κ d q t : ℝ) ≤
      bound_s_l_m_alt s (s_q_t_bound s q t) m *
        (d * (bound_q_m q m * (h - o) + (1 - 2 / (q_t_bound q t : ℝ)) * A - N - o) / scaling_factor_expression d q m h)

def main_bound_prop_j_positive_height_bound_framework_4_3 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : move_type (q_t_bound q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ recursive_sequence_definition d q (q_t_bound q t) s (s_q_t_bound s q t) m κ
          (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) j ∧
      recursive_sequence_definition d q (q_t_bound q t) s (s_q_t_bound s q t) m κ
          (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) j +
          1 / (composite_natural_number_function s m κ d q t : ℝ) ≤
        power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ j * (d * (h - o) / scaling_factor_expression d q m h)

def size_lower_bound_prop : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ j ≤ composite_natural_number_function s m κ d q t) ∧
    Fintype.card (move_type (q_t_bound q t)) ≤ composite_natural_number_function s m κ d q t ∧ 5 ≤ composite_natural_number_function s m κ d q t ∧ d + 1 ≤
        composite_natural_number_function s m κ d q t ∧
    m + 1 ≤ composite_natural_number_function s m κ d q t ∧ q + (q_t_bound q t) ^ 4 + bound_q_m q m + 1 ≤ composite_natural_number_function s m κ d q t ∧
    2 ≤ q_t_bound q t ∧ 5 * s + 2 ≤ s_q_t_bound s q t ∧
    10 * d * (2 * bound_q_m q m + 9 * d * q) ≤ composite_natural_number_function s m κ d q t

end bounded_height_framework.height_bound_framework
