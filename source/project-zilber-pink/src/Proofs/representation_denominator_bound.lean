import Proofs.iterated_power_tower
import Proofs.bounded_cocycle_span
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bounded_linear_independence_and_denominators : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, int_to_rat_coe z ∈ Submodule.span ℚ (int_to_rat_coe '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def group_representation_denominator_bound : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → indexed_function g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → cocycle_like_condition y → 2 ≤ B → (∀ k γ, sub_module_closure_inductive A k γ → shift_le_out (B ^ (k + 1)) (y γ)) →
  ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ φ : indexed_function g ℤ →+ indexed_function g ℤ,
    (∀ γ, p_adic_valuation_bound_spectral_decomposition_core l (φ (y γ))) ∨ fraction_ring_embedding K c fun γ => p_adic_valuation_bound_spectral_decomposition_core l (φ (y γ))
def conjugation_span_bound_number_theoretic_transfer_3 : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (A : Set G) (y : indexed_function g ℤ) (B : ℝ), 2 ≤ B →
  shift_le_out B y → (∀ a ∈ A, shift_le_out B (σ a).1 ∧ shift_le_out B (σ a)⁻¹.1 ∧ shift_le_out B (σ' a).1 ∧ shift_le_out B (σ' a)⁻¹.1) →
  (∀ k γ, sub_module_closure_inductive A k γ → shift_le_out ((B ^ c) ^ (k + 1)) (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹) ∧ shift_le_out ((B ^ c) ^ (k + 1)) (kronecker_conjugation_matrix (σ γ)) ∧
    shift_le_out ((B ^ c) ^ (k + 1)) (kronecker_conjugation_matrix (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, sub_module_closure_inductive A c (w i)) ∧
    LinearIndependent ℝ (fun i => int_to_real_matrix (kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      int_to_real_matrix (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹) ∈ span_of_integer_set (Set.range fun i => kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹)
def positive_definite_form_bound : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ approximation_growth_bounds.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ symm_implies g, ∃ H : indexed_function g ℝ, H.PosDef ∧
  (∀ y z, majorant_bound_xkt y (positive_definite_endomorphism (cast_to_complex τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, shift_le_out B (cast_to_complex τ) → shift_le_out (B ^ 2) H ∧ shift_le_out (B ^ 2) H⁻¹) ∧
  ∀ A B : matrix_over g ℝ, (fun p : fin_g_coproduct g × fin_g_coproduct g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * cast_to_complex τ * B * cast_to_complex τ * J (Fin g) ℝ).trace
def lie_algebra_invariant_vector_bound : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ approximation_growth_bounds.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, compatible_tau_lie 𝔩 τ → projection_structure_step_filtration_projection 𝔩 N v → diophantine_approx_class (cast_to_complex τ) (cast_to_complex τ) (int_to_real_matrix v) = 0 ∧
  (∀ y, majorant_bound_xkt (y * int_to_real_matrix v - int_to_real_matrix v * y) (positive_definite_endomorphism (cast_to_complex τ) (y * int_to_real_matrix v - int_to_real_matrix v * y)) ≤ 4 * N ^ 2 * majorant_bound_xkt y (positive_definite_endomorphism (cast_to_complex τ) y)) ∧
  (∀ B, 1 ≤ B → shift_le_out B (cast_to_complex τ) → shift_le_out (C * N * B ^ 4) v) ∧ (∀ x, diophantine_approx_class x x (int_to_real_matrix v) = 0 → x ∈ real_span_lie 𝔩.normalizer) ∧
  ∀ (α : multiplicative_submultiplicative g) coset_elem, compatible_data (omega_is_good α.1) 𝔩 coset_elem → projection_structure_step_filtration_projection coset_elem N (kronecker_conjugation_matrix α * v * kronecker_conjugation_matrix α⁻¹)
def commutator_denominator_bound : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → indexed_function g ℤ) (B : ℝ), compatible_tau_lie 𝔩 τ → projection_structure_step_filtration_projection 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, shift_le_out B (x i)) → LinearIndependent ℝ (fun i => int_to_real_matrix (x i)) →
  Stab (diophantine_approx_class (cast_to_complex τ) (cast_to_complex τ)) (Set.range x) → (∀ y ∈ span_of_integer_set (Set.range x), y * int_to_real_matrix v = int_to_real_matrix v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, p_adic_valuation_bound_spectral_decomposition_core l (x i * v - v * x i)) → l ∣ m
def two_representation_core_or_denominator : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, compatible_family_truncated_gauge_approximation ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, approx_condition_A (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, compatible_tau_lie 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : indexed_function g ℤ), (∀ γ, p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (ρ true γ * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def unipotent_element_core_or_denominator : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  compatible_family_truncated_gauge_approximation ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → approx_condition_A (ρ false) A B → shift_le_out B (commutator_kronecker ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → anti_commutes_with_J ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, compatible_tau_lie 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, p_adic_valuation_bound_spectral_decomposition_core l (commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def rational_core_bound : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 𝔥 witness_lie (N : ℕ), compatible_family_truncated_gauge_approximation ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, unimodular_closure_property 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → unimodular_closure_property witness_lie (τ false) → valuation_divisibility_property_bounded_integer_matrix_constructions (witness_lie : Set (matrix_over g ℚ)) N →
  compatible_tau_lie witness_lie (s false) → choice_admissibility (s false) ((N + 2) ^ c)

end matrix_quadratic_form_bounds.number_theoretic_transfer
