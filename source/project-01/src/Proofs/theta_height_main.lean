import Proofs.abelian_variety_heights
import Proofs.minkowski_lattice_bound_2
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.min : theta_abelian_variety_heights.rank_exchange_identity := fun _ M _ e s h => theta_abelian_variety_heights.P.minkowski_lattice_bounds.min M e s h
