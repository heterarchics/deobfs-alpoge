import Proofs.equivariant_height_growth

namespace matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec

abbrev message_space_type (g m : ℕ) : Type := ((Fin 4 → Fin m) × (Fin 4 → Fin m)) ⊕ extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m g k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {u : (Fin g → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))}

noncomputable def encoding_function (Z : abelian_cover_data c u k) (a : V (Fin g)) : message_space_type g m → ℂ :=
  Sum.elim (fun p => Z.quartic_form_product p.1 a * Z.quartic_form_product p.2 a ^ 63) (to_int_finsupp 4 Z.Ω (4 • a))

end matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map
