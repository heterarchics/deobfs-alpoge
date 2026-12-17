module
public import Proofs.theta_series_modular_lift

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix
open scoped MatrixGroups

theorem representation_composition_law_unconditional : representation_composition_law := by
  intro p _ ρ g h φ
  funext x
  simp only [weil_tensor_action, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
