import Proofs.bounded_height_existence_2
import Proofs.tower_degree_vanishing

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def lattice_from_period_matrix_abelian_variety_classification (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def isomorphic_lattices (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure theta_structure_matrix_quadratic_forms (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  fderiv_condition : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def bounding_constant_definition (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * tower_degree_bound_matrix_quadratic_forms g 2).factorial

def lattice_from_number_field_data (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open galois_stabilizer_spec NumberField in
  ∃ (K : field_structure_def) (_ : NumberField K) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ valuation_ring_structure A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : rule_entry K) (E : padic_data w), n < E.p → ramification_condition_ramification_uniformization A w) ∧ schematization_data (U := U) t u ∧ symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) ∧ (∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def wit_pigeonhole_existence : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, lattice_from_number_field_data n Λ → ∃ Λ' ∈ S, isomorphic_lattices Λ Λ'

end matrix_quadratic_forms_2
