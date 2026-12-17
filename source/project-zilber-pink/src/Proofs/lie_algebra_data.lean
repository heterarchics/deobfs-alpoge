import Proofs.symplectic_modular_forms
import Proofs.almost_complex_structure

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra
open Matrix almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (triplet_structure matrix_over symm_implies is_eigenvalue_condition)

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ)

structure group_action_separation_structure (g m : ℕ) where
  ρ : Fin n → matrix_over g ℚ
  z : Fin m → matrix_over g ℚ
  t : Fin m → ℝ
  τ₀ : triplet_structure g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  h_symplectic_condition : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  ring_hom_common_zero : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  exists_commute : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ symm_implies g
  cast_to_complex : is_eigenvalue_condition τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def main_subgroup_property : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ special_mu_set L →
    (∃ g m, Nonempty (group_action_separation_structure L J₀ g m)) → galois_scheme_definitions L J₀ Γ → structural_properties L J₀ Γ ∧
      (∀ V, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → {W | is_maximal_irreducible_in L J₀ Γ V W}.Finite) ∧ finite_cover_exists_irreducible_component_dimension_3 L J₀ Γ

end automorphic_forms_lie_algebra
