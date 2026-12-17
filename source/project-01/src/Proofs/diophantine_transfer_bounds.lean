import Proofs.iterated_power_tower
import Proofs.analytic_equiv_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def equivariance_and_bound_property : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ approximation_growth_bounds.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ symm_implies g, (∀ (γ : multiplicative_submultiplicative g) x, kigami_limit_function (H_det_one γ.1 τ) (gamma_matrix_over_ring ℝ γ *ᵥ x) = kigami_limit_function τ x) ∧
  (∀ B, 1 ≤ B → bounded_by_m B (cast_to_complex τ) → bounded_by_m (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ symm_implies g,
    (∀ (B μ : ℝ) (A : real_matrix g ℝ), 0 ≤ μ → bounded_by_m B (cast_to_complex τ) → bounded_by_m B (cast_to_complex τ') → (∀ x, kigami_limit_function τ' (A *ᵥ x) ≤ μ ^ 2 * kigami_limit_function τ x) →
      bounded_by_m (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : multiplicative_submultiplicative g, Eqv κ (H_det_one γ.1 τ) (H_det_one γ.1 τ')) ∧
      (∀ B, bounded_by_m B (cast_to_complex τ) → bounded_by_m (κ * B) (cast_to_complex τ')) ∧
      ∀ (B : ℝ) (γ : multiplicative_submultiplicative g), τ' = H_det_one γ.1 τ → bounded_by_m B (cast_to_complex τ) → bounded_by_m (C * B * κ) γ.1 ∧ bounded_by_m (C * B * κ) (γ⁻¹).1
def diophantine_approximation_property_number_theoretic_transfer : Prop := ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → size_bound_class X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := upper_set r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ upper_half_plane_abc_analytic_foundation, eval (upper_set r y u) (int_to_complex_polynomial h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → almost_every_def (int_to_complex_polynomial h) b o') ∧ eval o D ≠ 0 ∧ (R_zero_function (int_to_complex_polynomial h) b o).Finite ∧
    (R_zero_function (int_to_complex_polynomial h) b o).Nonempty ∧ ((R_zero_function (int_to_complex_polynomial h) b o).ncard : ℝ) ≤ X ∧ well_separated_set (R_zero_function (int_to_complex_polynomial h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → bounded_rational_point (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def connected_set_equivalence_property : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (product_formula_admissible (g + g) (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
  (ρ : Bool → Γ →* multiplicative_submultiplicative g), 2 ≤ X → size_bound_class X h → MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → all_second_components_in_set S → IsConnected S →
  partition_block S Γ ρ → (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → bounded_finite_cover_by_subgroup X S Γ → growth_and_diophantine_condition c₀ X S →
  ∃ r y n β affine_transform T A a τ₀, main_hypothesis_bundle_number_theoretic_transfer_3 (int_to_complex_polynomial h) S Γ ρ X r y n β affine_transform T ∧ full_data_transcendence_bounded_freeness c₀ ρ (projected_sym_set S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : multiplicative_submultiplicative g, bounded_by_m (Real.exp (X ^ c)) (cast_to_complex (H_det_one α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (H_det_one (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, structure_good_function (fun u => extract_bool_block j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end matrix_quadratic_form_bounds.number_theoretic_transfer
