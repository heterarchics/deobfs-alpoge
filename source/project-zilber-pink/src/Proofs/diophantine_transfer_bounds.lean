import Proofs.iterated_power_tower
import Proofs.analytic_equiv_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def equivariance_and_bound_property : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ approximation_growth_bounds.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ symm_implies g, (∀ (γ : multiplicative_submultiplicative g) x, quadratic_form_prop_consequence (multiplicative_action_instance γ.1 τ) (coord_is_special ℝ γ *ᵥ x) = quadratic_form_prop_consequence τ x) ∧
  (∀ B, 1 ≤ B → shift_le_out B (cast_to_complex τ) → shift_le_out (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ symm_implies g,
    (∀ (B μ : ℝ) (A : matrix_over g ℝ), 0 ≤ μ → shift_le_out B (cast_to_complex τ) → shift_le_out B (cast_to_complex τ') → (∀ x, quadratic_form_prop_consequence τ' (A *ᵥ x) ≤ μ ^ 2 * quadratic_form_prop_consequence τ x) →
      shift_le_out (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : multiplicative_submultiplicative g, Eqv κ (multiplicative_action_instance γ.1 τ) (multiplicative_action_instance γ.1 τ')) ∧
      (∀ B, shift_le_out B (cast_to_complex τ) → shift_le_out (κ * B) (cast_to_complex τ')) ∧
      ∀ (B : ℝ) (γ : multiplicative_submultiplicative g), τ' = multiplicative_action_instance γ.1 τ → shift_le_out B (cast_to_complex τ) → shift_le_out (C * B * κ) γ.1 ∧ shift_le_out (C * B * κ) (γ⁻¹).1
def diophantine_approximation_property_number_theoretic_transfer : Prop := ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → size_bound_class X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := zero_t r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, eval (zero_t r y u) (int_to_complex_polynomial h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → weight_exception_sum_bound (int_to_complex_polynomial h) b o') ∧ eval o D ≠ 0 ∧ (weight_ker_subgroup (int_to_complex_polynomial h) b o).Finite ∧
    (weight_ker_subgroup (int_to_complex_polynomial h) b o).Nonempty ∧ ((weight_ker_subgroup (int_to_complex_polynomial h) b o).ncard : ℝ) ≤ X ∧ well_separated_set (weight_ker_subgroup (int_to_complex_polynomial h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → bounded_rational_point (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def connected_set_equivalence_property : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point (g + g) (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
  (ρ : Bool → Γ →* multiplicative_submultiplicative g), 2 ≤ X → size_bound_class X h → MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → all_second_components_in_X S → IsConnected S →
  partition_block S Γ ρ → (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → finite_covering_number X S Γ → growth_and_diophantine_condition c₀ X S →
  ∃ r y n β affine_transform T A a τ₀, hypothesis_data (int_to_complex_polynomial h) S Γ ρ X r y n β affine_transform T ∧ hypothesis_structure_nonzero_weights c₀ ρ (projected_sym_set S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : multiplicative_submultiplicative g, shift_le_out (Real.exp (X ^ c)) (cast_to_complex (multiplicative_action_instance α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (multiplicative_action_instance (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, structure_good_function (fun u => extract_bool_block j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end matrix_quadratic_form_bounds.number_theoretic_transfer
