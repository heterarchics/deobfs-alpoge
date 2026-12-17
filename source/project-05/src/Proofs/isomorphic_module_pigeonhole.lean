import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Proofs.affine_spec_factorization
import Proofs.computable_function_closure

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open NumberField CategoryTheory

def isomorphic_modules_with_compatible_map {K : intermediate_field_Q_galois_scheme_definitions} (A B : proper_integral_group_obj K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : admissible_prime_spectrum A →+ admissible_prime_spectrum B), ∀ P,
    (φ P).to_monoid_hom = P.to_monoid_hom ≫ f.hom

def exists_conjugate_pair (g d n N : ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : Fin (N + 1) → proper_integral_group_obj K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, topological_krull_dim (A i) = g) →
  (∀ i (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p → torsion_fixed_by_automorphism (A i) w) → ∃ a b, a ≠ b ∧
    isomorphic_modules_with_compatible_map (A a) (A b)

end matrix_quadratic_forms
