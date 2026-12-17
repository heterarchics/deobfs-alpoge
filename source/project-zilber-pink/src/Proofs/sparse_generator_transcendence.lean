import Mathlib
import Proofs.ideal_transcendence_geometry
import Proofs.bounded_height_finiteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

open abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness MvPolynomial

noncomputable section

variable {n : ℕ}

def bounded_degree_cut (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def sparse_generator_exists (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = ideal_transcendence_degree q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def bounded_coordinate_dependence (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, j_related_by_hecke N (x a) (x i)

def coordinate_excess (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | bounded_coordinate_dependence (complex_affine_variety q) r} : ℕ) : ℤ) - (ideal_transcendence_degree q : ℤ)

def good_pair_relation (relation_monotone_zero_level : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → relation_monotone_zero_level q < relation_monotone_zero_level q'

def ex (n : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness 3 (n + 8)

def main_statement_univ : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → bounded_degree_cut Set.univ δ p → good_pair_relation coordinate_excess p q →
    sparse_generator_exists Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complex_affine_variety q, ∃ y ∈ complex_affine_variety q, x i ≠ y i) →
      (∀ x ∈ complex_affine_variety q, j_related_by_hecke N (x i) (x k)) → N ≤ δ ^ ex n

def saturation_set (n δ A B D : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def bounded_separated_set_def (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | good_pair_relation codimension_irreducible_component_dimension_3 p q}.Finite ∧ {q | good_pair_relation codimension_irreducible_component_dimension_3 p q}.ncard ≤ ω ∧ ∀ q, good_pair_relation codimension_irreducible_component_dimension_3 p q → sparse_generator_exists K ω q ∧
    (∀ i c, j_invariant_of_algebraic_tau c → (∀ x ∈ complex_affine_variety q, x i = c) → bounded_quadratic_algebraic_number ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complex_affine_variety q, ¬ j_invariant_of_algebraic_tau (x i)) → (∀ x ∈ complex_affine_variety q, j_related_by_hecke N (x i) (x k)) → N ≤ ω

def main_statement_field : Prop :=
  ∀ A B : ℕ, 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (abc_analytic_foundation.C.equivariance_data t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (abc_analytic_foundation.C.equivariance_data t) K₀ → Module.finrank (abc_analytic_foundation.C.equivariance_data t) K₀ ≤ D →
      bounded_degree_cut K₀ δ p → bounded_separated_set_def K₀ (saturation_set n δ A B D) p

end

end transcendence_approximation_main
