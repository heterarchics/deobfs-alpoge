import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.symplectic_complex_fundamentals

namespace group_action_lifting.T

open Complex Matrix ring_automorphism_lifting.K

abbrev gl_lift_valuation_cover := V (Fin 2)

abbrev int_2x2_matrix := Matrix (Fin 2) (Fin 2) ℂ

def six_element_vector_list : Fin 6 → extended_index_type_sieve_bilinear_intersection_axioms (Fin 2) 2 := ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]),
  (![0, 1], ![1, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

noncomputable def place_product_bound (i : Fin 6) : gl_lift_valuation_cover := scaled_y0 (six_element_vector_list i)

noncomputable def c_smul_formula (Ω : int_2x2_matrix) (i : Fin 6) (a : gl_lift_valuation_cover) : ℂ := relation_data_fast_growing_bounds_algebraic Ω (a + place_product_bound i) * relation_data_fast_growing_bounds_algebraic Ω (a - place_product_bound i)

end group_action_lifting.T
