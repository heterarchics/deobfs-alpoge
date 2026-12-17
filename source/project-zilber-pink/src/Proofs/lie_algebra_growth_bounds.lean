import Proofs.iterated_power_tower
import Proofs.lie_ideal_theta_series
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def lie_algebra_growth_bound_property : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ approximation_growth_bounds.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ →
  (∀ N, hermite_reduction_conditions c τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) N → bilinear_form_shift_operator.choice_admissibility (approx_star 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → bilinear_form_shift_operator.choice_admissibility (approx_star 𝔩) X → ∃ N : ℕ, valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def dual_lattice_point_bound_property : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ approximation_growth_bounds.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), hermite_reduction_conditions c τ → reduction_data_lie_adjugation_intertwining 𝔩 τ →
  valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) N → N ≤ X → bilinear_form_shift_operator.choice_admissibility (bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ)) X → ∃ N', bound_predicate τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def conjugated_matrix_entry_bound_property : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ approximation_growth_bounds.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : multiplicative_submultiplicative g) D v, hermite_reduction_conditions c τ → compatible_tau_lie 𝔫 τ →
  compatible_tau_lie 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ shifted_set 𝔫 τ → hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ') → projection_structure_step_filtration_projection 𝔷 D v →
  ∀ a b i j, |((γ.1 * primrec_fst_of_tuple v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def finite_set_containing_special_elements_property : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ approximation_growth_bounds.E 15 R₀ ∧
  ∀ (τ : triplet_structure g) (X Y : ℕ), hermite_reduction_conditions c τ → ∃ S : Finset (triplet_structure g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : multiplicative_submultiplicative g), stewart_theorem_identity 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X → τ' ∈ shifted_set 𝔫 τ → root_data_structure 𝔫 t τ' →
    |(t * t).trace| ≤ Y → hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ') → multiplicative_action_instance γ.1 τ' ∈ S
def module_rank_bound_property : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions) (S : Finset (triplet_structure g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, stabilizer_of_coloring k σ → ∃ (τ' : triplet_structure g) (u : _) (γ : multiplicative_submultiplicative g), is_Galois_equivariant_pair σ τ τ' u ∧ multiplicative_action_instance γ.1 τ' ∈ S) →
  ∃ k₁, monotone_predicate_le M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def lie_subalgebra_lattice_point_bound_property : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ approximation_growth_bounds.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, compatible_tau_lie 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → τ₁ ∈ shifted_set 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X →
  bound_predicate τ₁ N₁ → ∃ N, bound_predicate τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end matrix_quadratic_form_bounds.gaussian_sum_period_domain
