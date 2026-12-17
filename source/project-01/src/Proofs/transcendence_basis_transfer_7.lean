import Proofs.iterated_power_tower
import Proofs.galois_descent_vanishing_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation lattice_reindexing_linear_maps T_structure)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def vanishing_transfer_bounded_degree : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  cone_data_transcendence_cone_existence S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, T_structure f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def is_relation_transfer_bounded : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : index_data_structure g M m) t, cone_data_transcendence_cone_existence S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def transcendence_basis_auxiliary_polynomial : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ lattice_reindexing_linear_maps T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ linear_recurrence_and_polynomial_bounds.degree_2 T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : good_uniformization_hypotheses.bezout_coprime_data (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    T_structure J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = int_to_complex_polynomial (rename_polynomial_with_factor J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : integral_closure_with_rationals T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      good_uniformization_hypotheses.eval_mod_p (Q.P k) (card_fin_func_bound fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[kernel_sub T] L) k, σ (b k) ≠ b k → ∃ x ∈ integral_closure_with_rationals T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) ^ i
def main_statement_part1 : Prop := ∀ g M m n, growth_parameters g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, enriched_data I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    auxiliary_structure_for_height_bound I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = card_fin_func_bound (fun i => val ev (T i)) ∧ analytic_one p.2 = τ ∧ two_nat_definable p.2 = τ' ∧ p.2.2 = S
def main_statement_part2 : Prop := ∀ g M m n, growth_parameters g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  cone_data_transcendence_cone_existence (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ → growth_and_diophantine_condition c Y 𝒮
def main_statement_field_generation : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : field_data g L), cone_data_transcendence_cone_existence (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.density_condition_good_points_density I c₀ l ξ →
  (∀ k, G.ζ k ∈ over_element_in_subring T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ over_element_in_subring T ∧ 2 ^ g * N * G.U' a ∈ over_element_in_subring T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (kernel_sub T) (Set.range x) ∧ ∀ i, lattice_reindexing_linear_maps T (x i) (X ^ c) (2 ^ X ^ c)
def main_statement_finite_dimensional : Prop := ∀ g M m n, growth_parameters g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : field_data g L), cone_data_transcendence_cone_existence (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.density_condition_good_points_density I c₀ l ξ →
  FiniteDimensional (kernel_sub T) (G.K T ξ) ∧ Module.finrank (kernel_sub T) (G.K T ξ) ≤ (X + l) ^ c

end matrix_quadratic_form_bounds.number_theoretic_transfer
