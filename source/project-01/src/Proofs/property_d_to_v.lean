import Proofs.diophantine_implication_chains
import Proofs.graded_ideal_specialization

set_option autoImplicit false
theorem ideal_saturation_main_theorems.D.property_d_implies_property_v : ideal_saturation_main_theorems.D.base_hypotheses_bundle → ideal_saturation_main_theorems.D.system_compactness_condition := fun _ _ _ _ _ _ _ φ _ n => (ideal_saturation_main_theorems.D.index_type_main.spec φ n).elim fun _ h => ⟨_, _, h⟩
