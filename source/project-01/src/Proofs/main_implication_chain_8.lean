import Proofs.equiv_polynomial_axioms
import Proofs.homogeneous_ideal_span
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
theorem main_implication_main_implication_chain_5_3 : auxiliary_data_spectral_sl2_analytic → environment_bundle → homogeneous_ideal_nullstellensatz := fun _ _ _ _ _ _ _ I a b => height_bound_implications.transdegree_power_decomposition I a b
end ideal_saturation_main_theorems.E
