import Proofs.diophantine_implication_chains
import Proofs.ideal_membership_groebner

namespace ideal_saturation_main_theorems.D

theorem ideal_generation_from_finite_set_main_implication_chain_4_3 : base_hypotheses_bundle → ideal_generation_from_finite_set_main_implication_chain_4_2 := fun o _ _ _ _ _ _ => etale_subring_valuation.step_indicator_diff_orthogonal_pair_lattice_steps o.sat o.gen o.field o.prime_ideal_existence o.derive o.f_is_additive

end ideal_saturation_main_theorems.D
