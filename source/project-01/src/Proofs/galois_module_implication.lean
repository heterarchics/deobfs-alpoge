import Proofs.diophantine_implication_chains
import Proofs.matrix_polynomial_vanishing

namespace ideal_saturation_main_theorems.D

theorem galois_module_implication : base_hypotheses_bundle → vanishing_on_dyadic_matrices_implies_zero := fun _ _ _ P h =>
  matrix_bound_from_data.computable_binary_composition_computable_function_closure_5 (Subring.closure {(2 : ℚ)⁻¹}) (Subring.subset_closure (Set.mem_singleton _)) P fun _ _ a b => h _ ⟨a, b⟩

end ideal_saturation_main_theorems.D
