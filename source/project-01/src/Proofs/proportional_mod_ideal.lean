import Proofs.diophantine_axiom_framework
import Proofs.prime_ideal_valuation_2

namespace ideal_saturation_main_theorems
theorem punctured_neighborhood_boundedness : diophantine_hypotheses → proportional_mod_ideal := fun k => polynomial_pairing.from_avg k.sat k.field
end ideal_saturation_main_theorems
