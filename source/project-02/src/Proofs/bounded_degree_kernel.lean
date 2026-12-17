import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Proofs.affine_spec_factorization
import Proofs.computable_function_closure

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open NumberField in
def bounded_degree_kernel_property (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (σ : K →+* ℂ) (U : _)
    (t : Fin (topological_krull_dim A) → _) (u : _ →+ points_over_algebra A σ),
    Module.finrank ℚ K ≤ b → topological_krull_dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p → torsion_fixed_by_automorphism A w) →
      coordinate_chart_differentiability_structure (U := U) t u → P u.ker

end matrix_quadratic_forms
