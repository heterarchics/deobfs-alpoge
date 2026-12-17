import Proofs.diophantine_implication_chains
import Proofs.field_kernel_stabilizer

set_option autoImplicit false
theorem ideal_saturation_main_theorems.D.opaque_implication_D : ideal_saturation_main_theorems.D.base_hypotheses_bundle → ideal_saturation_main_theorems.D.stabilizer_finiteness_condition := fun o _ _ _ _ _ _ _ _ _ _ h => h.trans.elim fun _ => ideal_saturation_main_theorems.D.block_matrix_decomposition_2.from_avg o.matrix_substitution_polynomial o.derivation_axioms_2
