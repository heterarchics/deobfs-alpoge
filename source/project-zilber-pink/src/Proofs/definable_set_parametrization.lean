import Proofs.algebraic_independence_config
import Proofs.constructible_curve_infimum
import Proofs.subvariety_transcendence_framework

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Q
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial

def main_hypothesis_structure_hypothesis_chains_and_bounded_existence {B κ : Type} (b : ℕ) (X : Set B) (θ : B → κ → ℂ) (S : Set B) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, analytic_path_structure b P) ∧ S = {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}
variable (F : ℕ → ℕ)
def matrix_factorization_inductive : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R U, bounded_integral_element_bounded_integrality D R → basis_existence_decomposition.bounded_sum_inductive R U → D.Sub U → (h_omega_set D.L D.y₀ U).Nonempty → ∃ (H : data_bundle_almost_complex_lattice_automorphic) (α : _) (z : _),
  bounded_integral_element_bounded_integrality H (F R) ∧ neighborhood_structure (F R) α ∧ coordinate_integrality ℝ (F R) z ∧ compatible_embedding_structure H D α z ∧ h_omega_set D.L D.y₀ U = (map_to_real_x α *ᵥ · + z) '' H.X
def definable_set_for_groups : Prop := simplified_uniform_bound fun D C M R => ∀ Γ, D.tag_of M ≤ Γ → Γ ≤ D.tag_of 1 → ∀ S, lattice_invariant_set D.L D.y₀ Γ R S → main_hypothesis_structure_hypothesis_chains_and_bounded_existence (F R) D.X (C.θ M) S
def auxiliary_field_reduction : Prop := simplified_uniform_bound fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ' M (F R) ζ' ∧ fast_growing_bounds_algebraic.F.structure_equiv_lift D (C.θ M) θ' ζ' a ∧
    ∀ b S, growth_param_conditions b → main_hypothesis_structure_hypothesis_chains_and_bounded_existence b D.X (C.θ M) S → polynomially_definable_set D.L D.y₀ θ' (A 9 b) S
def composition_compatibility : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M Γ, 0 < M → D.tag_of M ≤ Γ → Γ ≤ D.tag_of 1 → ∀ S V W, is_maximal_irreducible_in D.L D.y₀ Γ V W →
  IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ W ⊆ S} S → supported_on_finset D.L D.y₀ Γ W (V ∩ S)
def main_statement_affine_parametrization : Prop := ∀ F, fast_growing_structure F → basis_existence_decomposition.separable_element F → basis_existence_decomposition.integral_basis_change F → matrix_factorization_inductive (iterate_99 F)
def main_statement_definable_sets : Prop := ∀ F, fast_growing_extends_ackermann F → self_referential_property F → matrix_factorization_inductive F → definable_set_for_groups (iterate_99 F)
def goal_g : Prop := fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → composition_compatibility → ∀ F, sufficient_hypotheses_structure F → auxiliary_field_reduction F → definable_set_for_groups F → existence_of_theta_zeta_configuration

end fast_growing_bounds_algebraic.Q
