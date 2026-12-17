import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace valuation_sum_formula_prop

private theorem sum_eq_weight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : spanning_communicator_condition dep) :
    ∑ l, iterated_power_tower_bounded_height_finiteness p b l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) b := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end valuation_sum_formula_prop

open valuation_sum_formula_prop in
theorem alias_of_weight_theorem : valuation_sum_formula_prop := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sum_eq_weight]
  simp only [degree_2, adjugate_times_eval, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end bounded_height_framework_2.witt_vector_valuation_filtration
