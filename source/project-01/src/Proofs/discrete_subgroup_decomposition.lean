import Proofs.abelian_variety_heights
import Proofs.lattice_submodule_projection
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.P_implies : theta_abelian_variety_heights.discrete_subgroup_structural_decomposition := fun _ _ _ _ Λ S _ h1 h2 h3 => theta_abelian_variety_heights.P.type_class.from_avg Λ S h1 h2 h3
