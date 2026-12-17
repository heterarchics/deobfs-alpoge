import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

namespace bounded_height_framework.reduced_basis_valuation

theorem trivial_instance_prop_h_p_q : prop_h_p_q := fun _ h_main_19 L Ω _ _ _ t hb f _ _ hf hφ hψ => finite_dg_structure.map₂ (h_main_19 L Ω t hb) f hf hφ hψ

end bounded_height_framework.reduced_basis_valuation
