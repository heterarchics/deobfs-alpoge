import Proofs.iterated_power_tower
import Proofs.carlson_transfer_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def analytic_bound_property : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ y : indexed_function g ℝ, ∃ F : upper_triangle_function g → indexed_function g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ transcendence_flatness_framework g, (diophantine_approx_class (upper_to_real_block w) (upper_to_real_block w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → shift_le_out B (upper_to_real_block w) →
    (shift_le_out μ y → shift_le_out (B ^ c * μ) (F w)) ∧ (shift_le_out μ (F w) → shift_le_out (B ^ c * μ) ((diophantine_approx_class (upper_to_real_block w) (upper_to_real_block w) ^ 2) y))
def group_representation_exp_bound : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y Z : ℝ),
  hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (τ₀ false)) → Y ≤ Z → ∃ (v : indexed_function g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ shift_le_out (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, unimodular_closure_property 𝔥 (τ false) ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def submonoid_closure_vanishing : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 (A : Set G) (B η : ℝ) (v : indexed_function g ℤ),
  compatible_family_truncated_gauge_approximation ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → approx_condition_A (ρ false) A B → shift_le_out B v → ∀ τ ∈ 𝒯, shift_le_out B (cast_to_complex (τ false)) →
  diophantine_approx_class (cast_to_complex (τ false)) (cast_to_complex (τ false)) (int_to_real_matrix v) = 0 → η * B ^ c ≤ 1 → (∀ γ, sub_module_closure_inductive A c γ →
    shift_le_out η ((diophantine_approx_class (cast_to_complex (multiplicative_action_instance (ρ false γ).1 (τ false))) (cast_to_complex (multiplicative_action_instance (ρ false γ).1 (τ false))) ^ 2) (int_to_real_matrix v))) →
  ∀ τ' ∈ 𝒯, diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false)) (int_to_real_matrix v) = 0
def lie_algebra_approximation : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ),
  hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), unimodular_closure_property 𝔥 (τ false) ∧
    valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, compatible_tau_lie 𝔥 (τ' false)
def equivalence_class_divisibility : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ) (α κ : multiplicative_submultiplicative g) b 𝔥 N v
  (K : ℕ), hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (multiplicative_action_instance α.1 (τ₀ false))) → ∀ s ∈ 𝒯, unimodular_closure_property 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ symm_implies g → (fun j => cond j (multiplicative_action_instance κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (multiplicative_action_instance κ.1 b) → s true ≠ multiplicative_action_instance κ.1 (s false) →
  choice_admissibility (s false) (Y ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class →
    ∀ v' : indexed_function g ℤ, fraction_ring_embedding K c fun γ =>
      p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹))
def unipotent_element_divisibility : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ) (α : multiplicative_submultiplicative g) (T : G) 𝔥 N v
  (K : ℕ), hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (multiplicative_action_instance α.1 (τ₀ false))) → ∀ s ∈ 𝒯, unimodular_closure_property 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (multiplicative_action_instance (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → anti_commutes_with_J ((ρ false T).1 - 1) →
  choice_admissibility (s false) (Y ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class →
    fraction_ring_embedding K c fun γ => p_adic_valuation_bound_spectral_decomposition_core l (commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1))

end matrix_quadratic_form_bounds.number_theoretic_transfer
