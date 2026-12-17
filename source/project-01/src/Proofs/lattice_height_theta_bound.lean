import Proofs.lattice_matrix_transfer
import Proofs.matrix_trace_roots

set_option autoImplicit false

theorem complex_torus_lattice.P.rel : complex_torus_lattice.poly_property_implication := complex_torus_lattice.P.root_coefficient_relations.from_avg
