import Proofs.chart_cover_morphism

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open NumberField IntermediateField

abbrev system_data_type : Type := List algebraic_closure_Q_galois_scheme_definitions × List (List (algebraic_closure_Q_galois_scheme_definitions × List ℕ))

def compatibility_condition_algebraic_height_bounds_5 {K : intermediate_field_Q_galois_scheme_definitions} (x : system_data_type) (A : proper_integral_group_obj K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : chart_data_matrix_quadratic_forms A.X (Fin x.1.length), c.lifts_to_affine (0 : admissible_prime_spectrum A).to_left_component x.1.get ∧
    ∀ y : Fin x.1.length → algebraic_closure_Q_galois_scheme_definitions, (∃ P : admissible_prime_spectrum A, c.lifts_to_affine P.to_left_component y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def bounded_degree_property_matrix_quadratic_forms (b n : ℕ) {K : intermediate_field_Q_galois_scheme_definitions} (A : proper_integral_group_obj K) : Prop :=
  topological_krull_dim A ≤ b ∧ ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p → torsion_fixed_by_automorphism A w

end matrix_quadratic_forms
