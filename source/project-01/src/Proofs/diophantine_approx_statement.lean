import Proofs.iterated_power_tower
import Proofs.analytic_chart_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def main_statement_univ : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (product_formula_admissible (g + g) (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative (g + g)))
  (ρ : Bool → Γ →* multiplicative_submultiplicative g), 2 ≤ X → size_bound_class X h → MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → all_second_components_in_set S → IsConnected S →
  partition_block S Γ ρ → (∀ γ ∈ Γ, approx_mod_integer 4 γ.1 1) → bounded_finite_cover_by_subgroup X S Γ → growth_and_diophantine_condition c₀ X S →
  ∃ r y n β affine_transform T, main_hypothesis_bundle_number_theoretic_transfer_3 (int_to_complex_polynomial h) S Γ ρ X r y n β affine_transform T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : indexed_function g ℤ) (K : ℕ) (κ : Fin n → multiplicative_submultiplicative g),
      lie_ideal_commutator_condition 𝔥 (sym (extract_bool_block false s.2.1)) → projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      choice_admissibility (sym (extract_bool_block false s.2.1)) (X ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ i,
          ((∃ b, structure_good_function (fun u => extract_bool_block false (β i u).1) b ∧ structure_good_function (fun u => extract_bool_block true (β i u).1) (extend_action (κ i) b)) →
            extract_bool_block true s.2.1 ≠ extend_action (κ i) (extract_bool_block false s.2.1) → ∀ v' : indexed_function g ℤ, fraction_ring_embedding K c fun γ : Γ =>
              derivation_structure_standard_etale_charts l (kronecker_conjugation_matrix (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → fraction_ring_embedding K c fun γ : Γ =>
            derivation_structure_standard_etale_charts l (commutator_kronecker ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end matrix_quadratic_form_bounds.number_theoretic_transfer
