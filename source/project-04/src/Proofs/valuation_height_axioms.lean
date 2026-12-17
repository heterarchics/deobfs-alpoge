import Proofs.empty_module_15
import Proofs.bounded_ackermann_dependence
set_option autoImplicit false
open IntermediateField E291425 algebraic_height_dependence transcendental_extension_setup bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace bounded_ackermann_dependence_framework

def bounded_ack_function_family : Prop := (∀ j j' x x', j ≤ j' → x ≤ x' → A j x ≤ A j' x') ∧ (∀ j x, hilbert_function_degree_bounds.T 99 x ≤ A j x) ∧
  (∀ j n x y, n ≤ y + 99 → x ≤ y → (A j)^[n] x ≤ A (j + 1) y) ∧ ∀ j x, 2 ≤ x → A j x ≤ ack (j + 5) x
def ackermann_growth_bounds_3 : Prop := ∀ g, {a | dimension_parameters g a}.encard ≤ (hilbert_function_degree_bounds.T 10 g : ℕ) ∧ (∀ a, dimension_parameters g a → ht_power_le_one a ≤ g + 1) ∧
  (∀ a ∈ galois_stability_and_eigenvalue_rigidity g, ht_power_le_one a ≤ g → dimension_parameters (hilbert_function_degree_bounds.T 20 g) a) ∧ (∀ a, size_bound_class g a → dimension_parameters (g + 2) a) ∧ (∀ q : ℤ, q.natAbs ≤ g → dimension_parameters (g + 1) q) ∧
  (∀ a, (∀ s : algebraic_closure_Q_ideal_saturation_main_theorems ≃ₐ[ℚ] algebraic_closure_Q_ideal_saturation_main_theorems, (∀ c, dimension_parameters g c → s c = c) → s a = a) → a ∈ galois_stability_and_eigenvalue_rigidity g) ∧
  ∃ _ : NumberField (galois_stability_and_eigenvalue_rigidity g), Module.finrank ℚ (galois_stability_and_eigenvalue_rigidity g) ≤ hilbert_function_degree_bounds.T 15 g ∧ (NumberField.discr (galois_stability_and_eigenvalue_rigidity g)).natAbs ≤ hilbert_function_degree_bounds.T 20 g
def number_theoretic_transfer : Prop := (∀ a b : algebraic_closure_Q_ideal_saturation_main_theorems, 0 ≤ ht_power_le_one a ∧ ht_power_le_one (a + b) ≤ ht_power_le_one a + ht_power_le_one b + 1 ∧ ht_power_le_one (a * b) ≤ ht_power_le_one a + ht_power_le_one b ∧ ∀ n : ℤ, ht_power_le_one (a ^ n) = n.natAbs * ht_power_le_one a) ∧
  ∀ (κ : Type) [Fintype κ] (g : ℕ) (w : κ → algebraic_closure_Q_ideal_saturation_main_theorems), (∀ P, main_estimates_and_descent g P → ht_power_le_one (aeval w P) ≤ g * (∑ l, ht_power_le_one (w l) + 1)) ∧
    ∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : algebraic_closure_Q_ideal_saturation_main_theorems), bounded_univariate_poly_of_mv g P → P.map (aeval w).toRingHom ≠ 0 →
      P.eval₂ (aeval w).toRingHom a = 0 → ht_power_le_one a ≤ (2 * g + 2) * (∑ l, ht_power_le_one (w l) + 1)
def height_amplification_under_independence : Prop := ∀ (L τ κ : Type) [Field L] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L),
  AlgebraicIndependent algebraic_closure_Q_ideal_saturation_main_theorems y → card τ ≤ g → card κ ≤ g → (∀ l, cardinality_bounded_dependence_with_constant y g (w l)) →
  (∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : L), bounded_univariate_poly_of_mv g P → P.map (aeval w).toRingHom ≠ 0 →
    P.eval₂ (aeval w).toRingHom a = 0 → cardinality_bounded_dependence_with_constant y (hilbert_function_degree_bounds.T 20 g) a) ∧ (∀ a, bounded_rational_expression g w a → cardinality_bounded_dependence_with_constant y (hilbert_function_degree_bounds.T 20 g) a) ∧
  (∀ a, AlgebraicIndependent algebraic_closure_Q_ideal_saturation_main_theorems w → cardinality_bounded_dependence_with_constant w g a → cardinality_bounded_dependence_with_constant y (hilbert_function_degree_bounds.T 20 g) a) ∧
  (¬ AlgebraicIndependent algebraic_closure_Q_ideal_saturation_main_theorems w → bounded_algebraic_dependence (hilbert_function_degree_bounds.T 20 g) w) ∧ (1 ≤ g → ∀ t, cardinality_bounded_dependence_with_constant y g (y t)) ∧ ∀ c, dimension_parameters g c → cardinality_bounded_dependence_with_constant y g (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems L c)
def valuation_ring_axiom : Prop := is_pull_family fun Ω _ _ _ _ G M => (∀ g u, g ≤ G → cardinality_bounded_dependence_with_constant M.y g u → M.compatibility_condition_extension_data_boundedness u ∧ (M.val u = 0 → u = 0)) ∧
  (∀ (κ : Type) (w : κ → Ω), (∀ l, M.compatibility_condition_extension_data_boundedness (w l)) → (∀ P : MvPolynomial κ algebraic_closure_Q_ideal_saturation_main_theorems, M.compatibility_condition_extension_data_boundedness (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧ ∀ P : MvPolynomial κ ℤ, M.compatibility_condition_extension_data_boundedness (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧
  (∀ u, M.compatibility_condition_extension_data_boundedness u → M.val u ≠ 0 → M.compatibility_condition_extension_data_boundedness u⁻¹ ∧ M.val u⁻¹ = (M.val u)⁻¹) ∧
  ∀ (p : Polynomial Ω) (p' : Polynomial algebraic_closure_Q_ideal_saturation_main_theorems) (c : algebraic_closure_Q_ideal_saturation_main_theorems), (∀ i, M.compatibility_condition_extension_data_boundedness (p.coeff i) ∧ M.val (p.coeff i) = p'.coeff i) → p' ≠ 0 →
    p'.eval c = 0 → ∃ z, p.eval z = 0 ∧ M.compatibility_condition_extension_data_boundedness z ∧ M.val z = c
end bounded_ackermann_dependence_framework
