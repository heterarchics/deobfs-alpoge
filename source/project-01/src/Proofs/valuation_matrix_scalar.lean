import Proofs.diophantine_implication_chains
import Proofs.binomial_valuation

set_option autoImplicit false
theorem ideal_saturation_main_theorems.D.D_implies : ideal_saturation_main_theorems.D.base_hypotheses_bundle → ideal_saturation_main_theorems.D.valuation_matrix_scalar_condition := fun _ N e L _ O A c he _ => ideal_saturation_main_theorems.D.field_extension_approximation.from_avg N e L O A c he
