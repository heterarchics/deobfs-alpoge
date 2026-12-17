import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace power_tower_sum_expansion

theorem sum_equals_power_expansion {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : spanning_communicator_condition dep) :
    ∑ l, iterated_power_tower_bounded_height_finiteness p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem finsupp_degree_eq_sum_monomial_lemmas {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : spanning_communicator_condition fun _ : ι => m + 1) : degree_2 p 1 b = ((∑ l, iterated_power_tower_bounded_height_finiteness p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_equals_power_expansion]
  simp only [degree_2, adjugate_times_eval, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end power_tower_sum_expansion

theorem support_bound_membership_instance : power_tower_sum_expansion := by
  intro p _ m K ι _ _ _ P d h
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show degree_2 p 1 b ≤ d
  rw [power_tower_sum_expansion.finsupp_degree_eq_sum_monomial_lemmas, div_le_iff₀ hp]
  exact_mod_cast h b hb

end bounded_height_framework_2.witt_vector_valuation_filtration
