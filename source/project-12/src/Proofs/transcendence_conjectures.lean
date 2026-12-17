import Proofs.quartic_invariant_curve

noncomputable section
namespace bounded_height_framework.quartic_invariant_dependence_conjectures
open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

def theta_kernel_operator_norm : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), good_four_tuple s →
  (eighth_power_decomposition fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * four_point_valuation_sum s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def circuit_complexity_encoding : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (good_four_tuple fun i => c i * x i ^ N) → scaled_log_height_bound 28 N c x

def main_arithmetic_geometry_results : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], transcendental_degree_one_with_rational_algebraic k L →
  kaehler_differential_rank k L ≤ 1 → order_ge_submodule k L

def finite_dimensional_kernel_conjecture : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], transcendental_degree_one_with_rational_algebraic k L →
  FiniteDimensional k (kaehler_differential_submodule_heights_valuations_kahler k L)

def sum_zero_implies_dependence_conjecture : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), eighth_power_decomposition u → exists_vanishing_invariant u

def dependence_implies_sum_zero_conjecture : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  exists_vanishing_invariant u → eighth_power_decomposition u

def implies_dependence_conjecture : Prop := surjective_pair_condition → dependence_implies_sum_zero_conjecture

def dual_extension_main_theorem : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ quartic_invariant u = 0 ∧ u ∉ curve_point_to_tuple '' elliptic_curve_set F}.Finite

def iterated_growth_contradiction : Prop := surjective_pair_condition → exists_nonzero_polynomial_d → dual_extension_main_theorem

def hypothesis_chain_a_quartic_invariant_dependence_conjectures : Prop := theta_kernel_operator_norm → sum_zero_implies_dependence_conjecture → log_height_upper_bound_quartic_invariant_dependence_conjectures

def hypothesis_chain_c_quartic_invariant_dependence_conjectures : Prop := log_height_upper_bound_quartic_invariant_dependence_conjectures → dual_extension_main_theorem → infinite_solution_set_equivalence

def hypothesis_implies : Prop := log_height_upper_bound_quartic_invariant_dependence_conjectures → dual_extension_main_theorem → two_eighth_power_finiteness

def hypothesis_chain_e_quartic_invariant_dependence_conjectures : Prop := circuit_complexity_encoding → weighted_sum_power_log_height_bound

def auxiliary_decomposition_data_height_bound_specialization : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), transcendental_degree_one_with_rational_algebraic k L ∧ symmetry_extension f t y

def hypothesis_chain_f : Prop := surjective_pair_condition → auxiliary_decomposition_data_height_bound_specialization → irreducible_and_injective_roots

def power_sum_condition_over_extension (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  transcendental_degree_one_with_rational_algebraic k L → kaehler_differential_rank k L ≤ 1 → squarefree_value_density k a → (good_four_tuple fun i => a i ^ N) → exists_vanishing_invariant fun i => a i ^ N

def complex_power_sum_condition : Prop := valuation_geometric_conditions.transcendental_ratio_implies_algebraic_independence_valuation_geometric_conditions → sum_zero_implies_dependence_conjecture → power_sum_condition_over_extension ℂ

def power_form_finiteness : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], power_sum_condition_over_extension k

def implication_chain_c_valuation_dichotomy_main : Prop := main_arithmetic_geometry_results → mordell_heights_and_laurent_derivatives → auxiliary_decomposition_data_height_bound_specialization → power_sum_condition_over_extension ℂ → power_form_finiteness

def transcendental_power_relation_bound : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), transcendental_degree_one_with_rational_algebraic k L → P ∈ elliptic_curve_set L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ kaehler_differential_rank k L

def hypothesis_chain_h : Prop := finite_dimensional_kernel_conjecture → transcendental_power_relation_bound

def power_sum_zero_classification : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  transcendental_degree_one_with_rational_algebraic k L → kaehler_differential_rank k L ≤ 1 → squarefree_value_density k a → ∑ i, a i ^ N = 0 → (exists_vanishing_invariant fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)

def hypothesis_chain_i : Prop := surjective_pair_condition → exists_nonzero_polynomial_d → transcendental_power_relation_bound → power_sum_zero_classification

def sub_equiv_mapped_inductive : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (eighth_power_decomposition fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ quadratic_pair_relation δ β γ (a ∘ swap_properties j)

def set_equality_via_pair_condition_quartic_invariant_dependence_conjectures_2 : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  squarefree_value_density k a → proportional_pair_condition ζ η a → span_set k a = {x | proportional_pair_condition ζ η x}

def set_equality_via_triple_condition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → squarefree_value_density k a → quadratic_pair_relation δ β γ a →
    span_set k a = {x | quadratic_pair_relation δ β γ x}

def existence_of_special_extension_quartic_invariant_dependence_conjectures : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), transcendental_degree_one_with_rational_algebraic k L ∧ kaehler_differential_rank k L = 1 ∧
    squarefree_value_density k a ∧ quadratic_pair_relation δ β γ a ∧ ∑ i, a i ^ 8 = 0

def main_implication_chain_quartic_invariant_dependence_conjectures : Prop := mordell_heights_and_laurent_derivatives → auxiliary_decomposition_data_height_bound_specialization → existence_of_special_extension_quartic_invariant_dependence_conjectures

def bounded_valuations_implies_structure_conjunction : Prop := power_form_finiteness → power_sum_zero_classification → dependence_implies_sum_zero_conjecture → sub_equiv_mapped_inductive → set_equality_via_pair_condition_quartic_invariant_dependence_conjectures_2 → set_equality_via_triple_condition → existence_of_special_extension_quartic_invariant_dependence_conjectures → eighth_power_sum_condition

end bounded_height_framework.quartic_invariant_dependence_conjectures
