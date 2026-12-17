import Mathlib
import Proofs.analytic_ode_continuation
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
    (β : ℂ → full_point G d e) : Prop where
  analytic : AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical
  mem : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β u ∈ S
  to_witness : ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def is_negligible (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def has_exponential_bound (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def finite_basis_property : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f bounded_coefficient_condition_bounded_growth_radical →
    (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → approximation_structure_probabilistic_independence_bounds G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (f u, β u) ∈ S) ∧
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = fiber_action_on_point γ (β u)
def hypotheses_for_branch_cover : Prop := group_action_analytic_cocycle → analytic_lift_along_path → finite_basis_property
def invariant_function_constancy_good_uniformization_hypotheses : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsPreconnected S → ∀ φ : full_point G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, fiber_action_on_point γ p.2) = φ p) →
    (∀ (β : ℂ → full_point G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ real_laplacian_complex (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → is_negligible fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def hypotheses_for_constancy : Prop := galois_module_decomposition → lattice_fundamental_domain_bound → subharmonic_constancy → finite_basis_property → invariant_function_constancy_good_uniformization_hypotheses
def cross_domain_galois_bound : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a bounded_coefficient_condition_bounded_growth_radical → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → has_exponential_bound fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def goal_d : Prop := nonvanishing_set_connected_symmetric_matrix_foundation → cross_domain_galois_bound
def invariant_function_dependence : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → ∀ F : full_point G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, fiber_action_on_point γ p.2) = F p) → (∀ β, Lift h S β → has_exponential_bound fun u => F (β u)) →
    algebraic_dependence_symmetric_matrix_foundation S Prod.fst F
def main_implication_invariance : Prop := group_action_analytic_cocycle → nonvanishing_set_connected_symmetric_matrix_foundation → finite_basis_property → cross_domain_galois_bound → invariant_function_dependence
def imaginary_linear_growth_implies_negligible_real : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k bounded_coefficient_condition_bounded_growth_radical → (∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, |(k u).im| ≤ C * (1 + u.im)) →
  is_negligible fun u => |(k u).re|
def main_implication_negligible : Prop := analytic_image_bound → imaginary_linear_growth_implies_negligible_real
def matrix_entry_growth_bound : Prop := ∀ (g : ℕ) (β : ℂ → upper_triangle_function g), AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g) →
  ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (∀ p, ‖β u p‖ ≤ C * entropy_bound_function u) ∧ ∀ i j, |upper_to_real_block (β u) i j| ≤ C * entropy_bound_function u
def main_implication_matrix_bound : Prop := galois_sum_bound → s_unit_equation_bound → strip_domain_existence → analytic_image_bound → matrix_entry_growth_bound
def sqrt_trace_subharmonic : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), matrix_analytic_on ℝ H {u0} → matrix_analytic_on ℝ K {u0} → matrix_analytic_on ℝ y {u0} → matrix_analytic_on ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, matrix_fderiv ℝ H u w = H u * matrix_fderiv ℝ K u (I * w) ∧
      H u * matrix_fderiv ℝ y u w = matrix_fderiv ℝ q u (I * w)) →
    0 ≤ real_laplacian_complex (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (real_laplacian_complex (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → matrix_fderiv ℝ y u0 1 = 0)
def main_implication_subharmonic_good_uniformization_hypotheses_2 : Prop := beta_representation_prop → sqrt_trace_subharmonic

end theta_series_lie_algebra.good_uniformization_hypotheses
