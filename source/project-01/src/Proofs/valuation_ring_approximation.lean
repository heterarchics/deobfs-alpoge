import Proofs.galois_action_dual_pair
import Proofs.galois_alg_closure_lift

set_option autoImplicit false

theorem complex_torus_lattice.P.project_x : complex_torus_lattice.all_embeddings_extend := fun _ e _ hK => ⟨complex_torus_lattice.P.approximation_data_structure_inner_product_convergence.r e hK, complex_torus_lattice.P.approximation_data_structure_inner_product_convergence.galois_hom_commutes_with_embedding e hK⟩
