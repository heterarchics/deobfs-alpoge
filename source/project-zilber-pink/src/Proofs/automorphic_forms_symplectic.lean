import Proofs.automorphic_form_data
import Proofs.diophantine_lie_approximation

set_option autoImplicit false
noncomputable section
namespace automorphic_forms
open Matrix Complex automorphic_forms.sl2_triple_structure_analytic_structural_axioms
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie separating_model_data multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR rational_theta_series Z_F_family unrestricted_homogeneous_eval_set lift_matrix_invariance filtration_pair compatible_tau_lie good_sequence_properties shifted_set approx_mod_integer)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def delta_to_real_matrix (δ : multiplicative_submultiplicative g) : matrix_over g ℝ := δ.1.map (Int.cast : ℤ → ℝ)
structure bounded_eigenfunction_condition (X : Set (triplet_structure g)) (M b : ℕ) (u : triplet_structure g → ℂ) : Prop where
  jet_implies : smooth_decay_condition X u
  inv : ∀ τ ∈ X, ∀ τ' ∈ X, ∀ s : ℂ, rational_theta_series M τ' = s • rational_theta_series M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ X, ‖u τ‖ ≤ C * ‖rational_theta_series M τ‖ ^ b
structure good_tuple_structure_polynomial_representation_and_determinant_solvers (𝔥 : Lie g) {G : Type} [Group G] (a : G → triplet_structure g → triplet_structure g) (j : G → triplet_structure g → ℂ) (w : ℕ) (G₀ : Subgroup G)
    (M : ℕ) (𝒯 : Finset (Finset (separating_model_data g M))) : Prop where
  exists_decomposition : theta_structure_torus_fourier_theta_series 𝔥 a j w
  compatible_structure_canonical_family : filtration_pair g M 𝒯
  top_divides_y0 : G₀.Normal
  fin : G₀.FiniteIndex
  rep : ∀ γ ∈ G₀, ∃ δ, structure_lt_m 𝔥 a j w γ δ
  sep : ∀ δ ∈ lift_matrix_invariance g M, ∀ τ ∈ h_omega_set 𝔥, multiplicative_action_instance δ.1 τ ∈ h_omega_set 𝔥 → ∃ γ ∈ G₀, ∀ σ ∈ h_omega_set 𝔥,
    a γ σ = multiplicative_action_instance δ.1 σ ∧ j γ σ ^ 2 = (den δ.1 σ).det ^ (2 * w)

def galois_height_theory : Prop := ∀ g, (∀ (δ : multiplicative_submultiplicative g) τ, extend_y_to_sum_type (delta_to_real_matrix δ) τ = multiplicative_action_instance δ.1 τ ∧ lower_left_block_action (delta_to_real_matrix δ) τ = den δ.1 τ) ∧
  (∀ δ : multiplicative_submultiplicative g, delta_to_real_matrix δ ∈ symplecticGroup (Fin g) ℝ) ∧ (∀ τ : triplet_structure g, extend_y_to_sum_type 1 τ = τ) ∧
  ∀ u ∈ symplecticGroup (Fin g) ℝ, smooth_decay_condition (symm_implies g) (fun τ => (lower_left_block_action u τ).det) ∧ (∀ p q, smooth_decay_condition (symm_implies g) fun τ => extend_y_to_sum_type u τ p q) ∧
    ∀ τ ∈ symm_implies g, extend_y_to_sum_type u τ ∈ symm_implies g ∧ cast_to_complex (extend_y_to_sum_type u τ) = u * cast_to_complex τ * u⁻¹ ∧
      ‖(lower_left_block_action u τ).det‖ ^ 2 * ((extend_y_to_sum_type u τ).map im).det = (τ.map im).det ∧ ∀ v ∈ symplecticGroup (Fin g) ℝ,
        extend_y_to_sum_type (v * u) τ = extend_y_to_sum_type v (extend_y_to_sum_type u τ) ∧ lower_left_block_action (v * u) τ = lower_left_block_action v (extend_y_to_sum_type u τ) * lower_left_block_action u τ
def galois_coercion_approximation : Prop := ∀ g (𝔥 : Lie g) τ₀, good_sequence_properties 𝔥 τ₀ → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ δ : multiplicative_submultiplicative g, approx_mod_integer M₀ δ.1 1 →
  ∀ τ ∈ h_omega_set 𝔥, multiplicative_action_instance δ.1 τ ∈ h_omega_set 𝔥 → seminorm_structure 𝔥 (delta_to_real_matrix δ)
def matrix_ring_hom_injectivity : Prop := ∀ g (𝔥 : Lie g) τ₀, good_sequence_properties 𝔥 τ₀ → ∀ u ∈ symplecticGroup (Fin g) ℝ, seminorm_structure 𝔥 u → ∃ N : ℕ, 0 < N ∧
  ∀ δ : multiplicative_submultiplicative g, approx_mod_integer N δ.1 1 → seminorm_structure 𝔥 (delta_to_real_matrix δ) → ∃ δ' : multiplicative_submultiplicative g, u * delta_to_real_matrix δ = delta_to_real_matrix δ' * u
def main_implication_chain_automorphic_forms_2 : Prop := galois_height_theory → matrix_ring_hom_injectivity → main_hypothesis_part_two
def is_regular_zero : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∀ b u, bounded_eigenfunction_condition (shifted_set 𝔩 τ₀) M b u →
  ring_like_structure_on_relation (shifted_set 𝔩 τ₀) (unrestricted_homogeneous_eval_set M) {τ ∈ shifted_set 𝔩 τ₀ | u τ = 0}
def automorphic_form_factorization : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j w G₀ M 𝒯, good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ eval_family_on_support 𝔥 a j w G₀, ∀ T ∈ 𝒯, ∃ e b : ℕ, 0 < e ∧ bounded_eigenfunction_condition (h_omega_set 𝔥) M b fun τ => Z_F_family M T τ * f τ ^ e
def matrix_trace_polynomial_growth : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j w G₀ M 𝒯, good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯 →
  ∃ Λ : Subgroup G, Λ.FiniteIndex ∧ (∀ γ ∈ Λ, ∃ δ ∈ lift_matrix_invariance g M, ∀ τ ∈ h_omega_set 𝔥, a γ τ = multiplicative_action_instance δ.1 τ) ∧
    ∀ h ∈ unrestricted_homogeneous_eval_set M, ∃ f ∈ eval_family_on_support 𝔥 a j w Λ, ∀ τ ∈ h_omega_set 𝔥, f τ = 0 ↔ h τ = 0
def m_def_14 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j w, theta_structure_torus_fourier_theta_series 𝔥 a j w →
  ∀ (Λ : Subgroup G), ∀ f ∈ eval_family_on_support 𝔥 a j w Λ,
    (Λ.Normal → ∀ γ, ∃ f' ∈ eval_family_on_support 𝔥 a j w Λ, ∀ τ ∈ h_omega_set 𝔥, f' τ = 0 ↔ f (a γ τ) = 0) ∧
    (Λ.FiniteIndex → ∀ Γ, ∃ f' ∈ eval_family_on_support 𝔥 a j w Γ, ∀ τ ∈ h_omega_set 𝔥, f' τ = 0 ↔ ∃ γ ∈ Γ, f (a γ τ) = 0)
def prop_canonical_bound : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j w G₀ M 𝒯, good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯 →
  ∀ Γ, G₀ ≤ Γ → ∀ W, ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Γ) W ↔ ring_like_structure_on_relation (h_omega_set 𝔥) (unrestricted_homogeneous_eval_set M) W ∧ theta_image_set a Γ W = W
def prop_implication_canonical_bound : Prop := is_regular_zero → automorphic_form_factorization → matrix_trace_polynomial_growth → m_def_14 → prop_canonical_bound
def weight_inclusion : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j w, theta_structure_torus_fourier_theta_series 𝔥 a j w →
  ∀ γ, ∀ 𝔨 ≤ 𝔥, ∃ h_finite_sub ≤ 𝔥, a γ '' h_omega_set 𝔨 = h_omega_set h_finite_sub
def lift_property_through_extension : Prop := ∀ (A : Type) (X S D : Set A) (𝓕 : Set (A → ℂ)) (is_toric_image_set : Set A → Prop), matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 X 𝓕 →
  matrix_quadratic_form_bounds.F.least_witness_exists X 𝓕 is_toric_image_set → is_toric_image_set S → D ⊆ S → (∀ Z Z', ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 Z' → Z ⊆ S → Z ∩ D ⊆ Z' → Z ⊆ Z') →
  matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 D 𝓕 ∧ (∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → W ⊆ S → is_irreducible_component_irreducible_component_dimension_3 D 𝓕 (W ∩ D)) ∧ irreducible_chain_indices D 𝓕 D = irreducible_chain_indices X 𝓕 S ∧
    matrix_quadratic_form_bounds.F.least_witness_exists D 𝓕 (fun Y => ∃ T, is_toric_image_set T ∧ T ⊆ S ∧ Y = T ∩ D) ∧
    (finite_witness_set X 𝓕 is_toric_image_set → finite_witness_set D 𝓕 fun Y => ∃ T, is_toric_image_set T ∧ T ⊆ S ∧ Y = T ∩ D)
def twist_bound_statement : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j w G₀ M 𝒯, good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ eval_family_on_support 𝔥 a j w ⊤, ∀ τ₀ ∈ h_omega_set 𝔥, f τ₀ ≠ 0 → ∃ k f', modular_form_structure 𝔥 a j w ⊤ k f' ∧ f' τ₀ ≠ 0 ∧
    (∀ τ ∈ h_omega_set 𝔥, f τ = 0 → f' τ = 0) ∧ ∃ C : ℝ, ∀ τ ∈ h_omega_set 𝔥, ‖f' τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C
def goal_g : Prop := galois_coercion_approximation → matrix_trace_polynomial_growth → m_def_14 → prop_canonical_bound → weight_inclusion → lift_property_through_extension → field_galois_approximation

example {A : Type} (X : Set A) 𝓕 is_toric_image_set : finite_witness_set X 𝓕 is_toric_image_set = matrix_quadratic_form_bounds.F.finite_witness_set X 𝓕 is_toric_image_set ∧
  finite_cover_exists_irreducible_component_dimension_3 X 𝓕 is_toric_image_set = matrix_quadratic_form_bounds.F.finite_cover_exists_irreducible_component_dimension_3 X 𝓕 is_toric_image_set := ⟨rfl, rfl⟩

end automorphic_forms
