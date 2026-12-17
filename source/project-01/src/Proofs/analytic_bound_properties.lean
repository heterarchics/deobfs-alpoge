import Proofs.iterated_power_tower
import Proofs.carlson_transfer_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def analytic_bound_property : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ y : indexed_function g ℝ, ∃ F : upper_triangle_function g → indexed_function g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ transcendence_flatness_framework g, (left_minus_right_mul (upper_to_real_block w) (upper_to_real_block w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → bounded_by_m B (upper_to_real_block w) →
    (bounded_by_m μ y → bounded_by_m (B ^ c * μ) (F w)) ∧ (bounded_by_m μ (F w) → bounded_by_m (B ^ c * μ) ((left_minus_right_mul (upper_to_real_block w) (upper_to_real_block w) ^ 2) y))
def group_representation_exp_bound : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y Z : ℝ),
  full_data_transcendence_bounded_freeness c₀ ρ 𝒯 A a τ₀ Y → bounded_by_m (Real.exp Y) (cast_to_complex (τ₀ false)) → Y ≤ Z → ∃ (v : indexed_function g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ bounded_by_m (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, lie_ideal_commutator_condition 𝔥 (τ false) ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def submonoid_closure_vanishing : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 (A : Set G) (B η : ℝ) (v : indexed_function g ℤ),
  smooth_nonvanishing_theta_structure ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → approx_condition_A (ρ false) A B → bounded_by_m B v → ∀ τ ∈ 𝒯, bounded_by_m B (cast_to_complex (τ false)) →
  left_minus_right_mul (cast_to_complex (τ false)) (cast_to_complex (τ false)) (int_to_real_matrix v) = 0 → η * B ^ c ≤ 1 → (∀ γ, sub_module_closure_inductive A c γ →
    bounded_by_m η ((left_minus_right_mul (cast_to_complex (H_det_one (ρ false γ).1 (τ false))) (cast_to_complex (H_det_one (ρ false γ).1 (τ false))) ^ 2) (int_to_real_matrix v))) →
  ∀ τ' ∈ 𝒯, left_minus_right_mul (cast_to_complex (τ' false)) (cast_to_complex (τ' false)) (int_to_real_matrix v) = 0
def lie_algebra_approximation : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ),
  full_data_transcendence_bounded_freeness c₀ ρ 𝒯 A a τ₀ Y → bounded_by_m (Real.exp Y) (cast_to_complex (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), lie_ideal_commutator_condition 𝔥 (τ false) ∧
    is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, compatible_tau_lie 𝔥 (τ' false)
def equivalence_class_divisibility : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ) (α κ : multiplicative_submultiplicative g) b 𝔥 N v
  (K : ℕ), full_data_transcendence_bounded_freeness c₀ ρ 𝒯 A a τ₀ Y → bounded_by_m (Real.exp Y) (cast_to_complex (H_det_one α.1 (τ₀ false))) → ∀ s ∈ 𝒯, lie_ideal_commutator_condition 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ symm_implies g → (fun j => cond j (H_det_one κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (H_det_one κ.1 b) → s true ≠ H_det_one κ.1 (s false) →
  choice_admissibility (s false) (Y ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class →
    ∀ v' : indexed_function g ℤ, fraction_ring_embedding K c fun γ =>
      derivation_structure_standard_etale_charts l (kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹))
def unipotent_element_divisibility : Prop := ∀ g c₀, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ) (α : multiplicative_submultiplicative g) (T : G) 𝔥 N v
  (K : ℕ), full_data_transcendence_bounded_freeness c₀ ρ 𝒯 A a τ₀ Y → bounded_by_m (Real.exp Y) (cast_to_complex (H_det_one α.1 (τ₀ false))) → ∀ s ∈ 𝒯, lie_ideal_commutator_condition 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (H_det_one (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → subring_second_projection_condition ((ρ false T).1 - 1) →
  choice_admissibility (s false) (Y ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class →
    fraction_ring_embedding K c fun γ => derivation_structure_standard_etale_charts l (commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1))

end matrix_quadratic_form_bounds.number_theoretic_transfer
