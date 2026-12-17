import Proofs.bivariate_bijection

noncomputable section
namespace bounded_height_framework.valid_construction.sector_bijection_conjectures
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
open scoped Polynomial

def polar_sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def biquadratic_sector_bijection_property : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ polar_sector s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

structure linear_sector_transform where
  (a b c d : ℤ)
  α : ℝ
  det : a * d - b * c = 1 ∨ a * d - b * c = -1
  pos : 0 < α

def linear_sector_transform.set (p : linear_sector_transform) : Set (ℚ × ℚ) := {z | (p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2) ∈ rational_line_region p.α}

def good_set_existence (S : Set (ℚ × ℚ)) : Prop := ∃ P : List linear_sector_transform, P ≠ [] ∧ ∀ z, z ∈ S ↔ ∃ p ∈ P, z ∈ p.set

def polynomial_bijection_on_set (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) : Prop :=
  Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S} (Set.range (Nat.cast : ℕ → ℚ))

def main_sieve_estimate : Prop := ∀ s t : ℝ, s < t → good_set_existence {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ polar_sector s t}

def high_degree_bijection_implies_property : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), good_set_existence S → polynomial_bijection_on_set f S → 3 ≤ f.totalDegree → bounded_value_set_cardinality f S

def main_conjecture_chain_sector_bijection_conjectures : Prop :=
  filter_properties_axiom → algebraic_equivariance_properties → degree_ge3_implies_one_of_two_properties → dense_subspace_structure → non_injectivity_on_fewpoints_set → representability_implies_density → density_implies_missing_natural → high_degree_bijection_implies_property

def polynomial_parametrization_of_set : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), good_set_existence S → polynomial_bijection_on_set f S → bounded_value_set_cardinality f S →
  ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
    val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def conjecture_a_implies_b_sector_bijection_conjectures : Prop := rational_value_counting_bound → polynomial_parametrization_of_set

def all_degree_two_forms : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), good_set_existence S → polynomial_bijection_on_set f S → f.totalDegree = 2

def conjecture_chain_to_degree_two : Prop := finite_polynomials_avoided → high_degree_bijection_implies_property → polynomial_parametrization_of_set → all_degree_two_forms

def conjecture_degree_two_to_result_sector_bijection_conjectures_3 : Prop := main_sieve_estimate → all_degree_two_forms → biquadratic_sector_bijection_property

end bounded_height_framework.valid_construction.sector_bijection_conjectures
