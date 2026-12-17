import Proofs.iterated_power_tower
import Proofs.bilinear_form_shift_operator
set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def submodule_diophantine_bound_bilinear_form_shift_operator : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → choice_admissibility (U : Set (Matrix ι ι ℚ)) X → choice_admissibility (via_tendsto (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (nondegenerate_set (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, dense_predicate (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def submodule_operations_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → choice_admissibility U X → choice_admissibility U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → choice_admissibility {x | anti_commuting_with_J E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), choice_admissibility (U : Set (Matrix ι ι ℚ)) X → choice_admissibility (U' : Set (Matrix ι ι ℚ)) X →
    choice_admissibility ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    choice_admissibility ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ choice_admissibility (commutator_set (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def rational_projection_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), hermitian_complex_structure E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, rational_to_real_matrix P *ᵥ x ∈ W) ∧ (∀ x ∈ W, rational_to_real_matrix P *ᵥ x = x) ∧
    (∀ x y, sigma_ratio E (rational_to_real_matrix P *ᵥ x) y = sigma_ratio E x (rational_to_real_matrix P *ᵥ y)) ∧ P ∈ has_injective_code J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def main_theorem_implication_bounded_height_finiteness : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), relation_data_fast_growing_bounds_algebraic E J θ → bounded_integral_family_bilinear_form_shift_operator k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  good_structure_bilinear_form_shift_operator J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → stabilizer_of_intermediate_field E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * w').trace = z
def self_adjoint_projection_bound_bilinear_form_shift_operator_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), hermitian_complex_structure E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → good_structure_bilinear_form_shift_operator J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * y).trace = (xᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (int_matrix_to_rat_bilinear_form_shift_operator z) = int_matrix_to_rat_bilinear_form_shift_operator z') ∧
    ∀ (N : ℤ) u, commuting_intertwiner_property J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (int_matrix_to_rat_bilinear_form_shift_operator u) = int_matrix_to_rat_bilinear_form_shift_operator (u + N • m)
def lie_subalgebra_diophantine_bound_bilinear_form_shift_operator_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), relation_data_fast_growing_bounds_algebraic E J θ → bounded_integral_family_bilinear_form_shift_operator k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  closed_under_commutators (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, in_every_lie_subalgebra_containing_J J x) → dense_predicate (𝔫 : Set (Matrix ι ι ℚ)) q →
  stabilizer_of_intermediate_field E θ k (fun N u => commuting_intertwiner_property J N u ∧ setwise_intertwiner_property (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  choice_admissibility (has_injective_code J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, dense_predicate (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end bilinear_form_shift_operator
