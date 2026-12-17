import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.exponential_object_data
import Proofs.schematization_data

namespace axiom_bundle

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain galois_stabilizer_arithmetic
variable {K F : field_structure_def}

def to_int_finsupp {I : Type} (y : I → K) : I → algebraic_closure_Q_galois_stabilizer_arithmetic := fun i => y i

end axiom_bundle
