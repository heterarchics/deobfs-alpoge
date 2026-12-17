import Proofs.boltzmann_partition_energy_bounds
import Proofs.homogeneous_vanishing_bounds
import Proofs.witt_vector_matrix_action
import Auxiliary.geometric_series_orthogonality
import Auxiliary.geometric_series_inequalities
import Auxiliary.witt_vector_teichmuller

namespace bounded_height_framework_2.witt_vector_weighted_frobenius
def half_power_of_two (l : ℕ) : ℕ := 2 ^ (l - 3)
def composite_bound_b (l : ℕ) : ℕ := (16 * l + 34) * (half_power_of_two l + 1) ^ 2
def witt_vector_dimension (l : ℕ) : ℕ := weighted_degree_support.bound_r_m_N 2 (half_power_of_two l) (composite_bound_b l)
end bounded_height_framework_2.witt_vector_weighted_frobenius

open MvPolynomial
noncomputable section
namespace bounded_height_framework_2.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def pc_pr_decomposition (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →ₐ[K] computable_with_exp_bound K (const_fin_fun 2 (m + 1)) :=
  ev K _ (valuation_weight_filtration.H_det_one B' (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K))
def fin2_decompose (e : ℕ) : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →ₐ[K] computable_with_exp_bound K (const_fin_fun 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff 0) *
      valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff ^ e, teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 1]
def new_structure_instance (e : ℕ) : valuation_ring_structure p (Fin 2) (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) :=
  ![teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2, teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0]
def support_weight_condition (e g : ℕ) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) : Prop :=
  ∀ a ∈ (fin2_decompose p K m e Q).support, g + iterated_power_tower_bounded_height_finiteness p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def weighted_finsupp_weight_witt_vector_weighted_frobenius (p m : ℕ) (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def frame_support_weight_bound_witt_vector_weighted_frobenius_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))), ∀ b ∈ (pc_pr_decomposition p K m B' (monomial a 1)).support,
    iterated_power_tower_bounded_height_finiteness p b 0 + iterated_power_tower_bounded_height_finiteness p b 1 = iterated_power_tower_bounded_height_finiteness p a 0 + iterated_power_tower_bounded_height_finiteness p a 1 ∧ weighted_finsupp_weight_witt_vector_weighted_frobenius p m b ≤ weighted_finsupp_weight_witt_vector_weighted_frobenius p m a

def frame_step_component_bound_witt_vector_weighted_frobenius_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))),
  (∀ b ∈ (fin2_decompose p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = iterated_power_tower_bounded_height_finiteness p a 0 ∧ iterated_power_tower_bounded_height_finiteness p b 1 = iterated_power_tower_bounded_height_finiteness p a 1 ∧
    weighted_finsupp_weight_witt_vector_weighted_frobenius p m b ≤ weighted_finsupp_weight_witt_vector_weighted_frobenius p m a) ∧ support_weight_condition p K m 1 0 (monomial a 1)

def witt_vector_pair_decomposition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → parameter_constraints_main_result_estimates q m D i N T →
  ∃ P : computable_with_exp_bound K (const_fin_fun 2 (m + 1)), P ≠ 0 ∧ P ∈ weight_eq_submodule p _ K 1 N ∧ ∀ v, pc_pr_decomposition p K m (B' v) P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {0}) (D + i) ∧
    ∀ e, 1 ≤ e → support_weight_condition p K m e ((e - 1) * (D * p ^ m)) (pc_pr_decomposition p K m (B' v) P)

def polynomial_divisibility_from_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))),
  ¬ p ∣ e → support_weight_condition p K m e g Q → X (eval_unit_family m) ^ g ∣ ev K _ (new_structure_instance p K m e) Q

def derivative_divisibility_preservation_witt_vector_weighted_frobenius_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))), B' * B = 1 →
  X (eval_unit_family m) ^ g ∣ ev K _ (valuation_weight_filtration.H_det_one B' (new_structure_instance p K m e)) P →
  X (eval_unit_family m) ^ g ∣ X (eval_unit_family m) ^ ((e + m) * (iterated_power_tower_bounded_height_finiteness p I 0 + iterated_power_tower_bounded_height_finiteness p I 1)) * ev K _ (valuation_weight_filtration.H_det_one B' (new_structure_instance p K m e)) (D p K I P)

def substitution_coefficient_estimates : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → parameter_constraints_main_result_estimates 3 m D i N T → ∃ P : computable_with_exp_bound K (const_fin_fun 2 (m + 1)), P ≠ 0 ∧ P ∈ weight_eq_submodule p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ derivative_constraint_submodule p K m v e ((e - 1) * D)

def chain_implication_first : Prop := main_combinatorial_inequality → frame_support_weight_bound_witt_vector_weighted_frobenius_2 → frame_step_component_bound_witt_vector_weighted_frobenius_2 → witt_vector_pair_decomposition
def chain_implication_second : Prop := witt_vector_pair_decomposition → polynomial_divisibility_from_condition → derivative_divisibility_preservation_witt_vector_weighted_frobenius_2 → substitution_coefficient_estimates
def cc_implies_final_weighted_degree_support_2 : Prop := specialized_feasibility → substitution_coefficient_estimates → weighted_degree_support.NullstellensatzCertificate → monic_polynomial_factorization_bound 4 half_power_of_two witt_vector_dimension

theorem main_theorem_with_all_hypotheses (mean : partition_nonzero_finite) (tail : tail_bound) (pole : tail_bound_implies_cross_term_bound_witt_vector_weighted_frobenius_3) (count : main_theorem_dependency)
    (lemma_nat_inequality : specialized_feasibility) (frame : frame_support_weight_bound_witt_vector_weighted_frobenius_2) (fin2_decompose : frame_step_component_bound_witt_vector_weighted_frobenius_2) (ex : chain_implication_first) (new_structure_instance : polynomial_divisibility_from_condition)
    (deriv : derivative_divisibility_preservation_witt_vector_weighted_frobenius_2) (aux : chain_implication_second) (cert : cc_implies_final_weighted_degree_support_2) :
    substitution_coefficient_estimates ∧ (weighted_degree_support.NullstellensatzCertificate → monic_polynomial_factorization_bound 4 half_power_of_two witt_vector_dimension) :=
  have h := aux (ex (count mean (pole tail)) frame fin2_decompose) new_structure_instance deriv
  ⟨h, cert lemma_nat_inequality h⟩

end bounded_height_framework_2.witt_vector_weighted_frobenius
