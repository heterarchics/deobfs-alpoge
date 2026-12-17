import Proofs.galois_action_dual_pair
import Proofs.cartesian_group_hom

set_option autoImplicit false

theorem complex_torus_lattice.P.up : complex_torus_lattice.ultrafilter_limit_structure_probabilistic_independence_bounds_2 := fun _ _ A _ => complex_torus_lattice.P.torsion_morphism_algebraic_geometry.up _ (by simp [abelian_variety_computability.spec_map_of_ring_hom_abelian_variety_classification]) A.toGrp
