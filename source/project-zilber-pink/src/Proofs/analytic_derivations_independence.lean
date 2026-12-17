import Proofs.analytic_flow_specialization
import Proofs.orbit_set_good_sets
import Proofs.analytic_chart_polynomial_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.G
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds (is_algebraically_dependent matrix_eq_entrywise)
variable (D : data_bundle_almost_complex_lattice_automorphic)

def is_congruent_to_identity_off_diag (y : vec_2 D.n ℝ) (Q : sq_matrix D.n ℂ) : Prop := (1 - D.filter_add_step y) * Q = 0 ∧ ∃ u, Q * u = D.filter_add_step y
def weighted_matrix_sum {n m : ℕ} (c : Option (Fin m) × Option (Fin m) → sq_matrix n ℂ) (η : Fin m → ℂ) : sq_matrix n ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
def optional_eval_inverse {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (h : MvPolynomial κ ℂ) (y : A) (o : Option κ) : ℂ :=
  o.elim (eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ y) h)⁻¹ (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ y)
def exists_bounded_solution_with_divisibility (M : ℕ) (S : Set (vec_2 D.n ℝ)) : Prop := ∃ U y, D.compatible_tau_lie U y ∧ S = jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)

def parametric_solver_property : Prop := def_inductive_property_over_bases fun D _ κ _ θ => ∀ c : chart_data_structure D, ∀ y₁ ∈ D.X, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ)
  (H : (Fin c.N → ℂ) → sq_matrix D.n ℂ) (X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ) (a : Fin c.N → Option κ → MvPolynomial (Option κ) ℂ)
  (B : Fin c.N → sq_matrix D.n (MvPolynomial (Option κ) ℂ)), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
  (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧
  (∀ z, (∀ f, (∀ y ∈ D.X, eval (θ y) h ≠ 0 → eval (optional_eval_inverse θ c₀ h y) f = 0) → eval z f = 0) →
    ∃ y ∈ D.X, eval (θ y) h ≠ 0 ∧ optional_eval_inverse θ c₀ h y = z) ∧
  ∀ v ∈ c.Ω, eval (θ (c.pt v)) h ≠ 0 → θ (c.pt v) c₀ ≠ 0 ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
    D.filter_add_step D.y₀ * H v * D.filter_add_step (c.pt v) = H v * D.filter_add_step (c.pt v) ∧ D.filter_add_step (c.pt v) * (H v)⁻¹ * D.filter_add_step D.y₀ = (H v)⁻¹ * D.filter_add_step D.y₀ ∧
    (∀ z, ∃ r : Fin c.N → ℂ, z = ∑ k, r k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => optional_eval_inverse θ c₀ h (c.pt v) o) v (X k v) = eval (optional_eval_inverse θ c₀ h (c.pt v)) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((B k).map (eval (optional_eval_inverse θ c₀ h (c.pt v))) * H v) p q
def def_covering_existence : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ (c : chart_data_structure D) W W' (c₀ : κ) U y, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W →
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W' → ¬ W ⊆ W' → (∀ x ∈ D.X, x ∉ W' → θ x c₀ ≠ 0) → D.compatible_tau_lie U y →
  W ⊆ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) → ∃ γ ∈ D.tag_of M, ∃ (j : Fin (matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W) → κ)
    (s : (Fin (matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W) → ℂ) → Fin c.N → ℂ), AnalyticAt ℂ s 0 ∧ s 0 ∈ c.Ω ∧ c.pt (s 0) ∉ W' ∧
    ∀ᶠ τ in 𝓝 0, c.pt (s τ) ∈ W ∩ multiplicative_action_instance γ '' D.shifted_set U y ∧
      ∀ i, matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt (s τ)) (j i) = matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt (s 0)) (j i) + τ i
def partition_of_unity_data : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D) U y₁, D.compatible_tau_lie U y₁ → ∃ (q : _ → sq_matrix D.n ℂ) (η : (Fin c.N → ℂ) → Fin (D.product_height U y₁) → ℂ)
  (R : (Fin c.N → ℂ) → sq_matrix D.n ℂ), (∀ y ∈ D.X, ∀ z, is_congruent_to_identity_off_diag D y (weighted_matrix_sum q z) → y ∈ D.shifted_set U y₁) ∧ ∀ v ∈ c.Ω, AnalyticAt ℂ η v ∧
    (∀ i i', AnalyticAt ℂ (fun v => R v i i') v) ∧ (c.pt v ∈ D.shifted_set U y₁ → (1 - D.filter_add_step (c.pt v)) * weighted_matrix_sum q (η v) = 0 ∧
      weighted_matrix_sum q (η v) * R v * D.filter_add_step (c.pt v) = D.filter_add_step (c.pt v))
def order_comparison_on_ball : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (y : ℂ → vec_2 D.n ℝ) (Q : ℂ → sq_matrix D.n ℂ) (a : ℕ), D.is_good_embedding_p_adic_galois_framework y → matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise Q) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, is_congruent_to_identity_off_diag D (y t) (Q t)) → is_algebraically_dependent a (matrix_eq_entrywise Q) → is_algebraically_dependent a fun t => D.co D.y₀ (y t)
def definable_lattice_transfer : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ U, ∃ (𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ)) (m : ℕ),
  (∀ y, D.compatible_tau_lie U y → D.product_height U y = m) ∧ ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ q)) f = 0) ↔
      ∃ y, D.compatible_tau_lie U y ∧ p ∈ jet_universe_contains_special_set (D.tag_of M) {y} ∧ q ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y))
def irreducible_component_condition : Prop := def_inductive_property_over_bases fun D M _ _ θ => matrix_quadratic_form_bounds.F.least_witness_exists D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) (exists_bounded_solution_with_divisibility D M) ∧
  ∀ W (𝒞 : Set (Set (vec_2 D.n ℝ))), matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W → 𝒞.Countable →
    (∀ Z ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def finite_chart_decomposition : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ V, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) V → ∃ 𝒰 : Set (nat_le_mul_class D.n), 𝒰.Finite ∧
  ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) (exists_bounded_solution_with_divisibility D M) V W → ∃ U ∈ 𝒰, ∃ y, D.compatible_tau_lie U y ∧
    IsLeast {S | exists_bounded_solution_with_divisibility D M S ∧ W ⊆ S} (jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y))
def main_convergence_implication : Prop := ultrafilter_limit_specialization → domain_topology_conditions → parametric_solver_property → def_covering_existence → partition_of_unity_data → order_comparison_on_ball → definable_lattice_transfer → irreducible_component_condition → good_uniformization_hypotheses → master_axioms → F.theta_abelian_variety_heights → F.axiom_equivariance → finite_chart_decomposition
def secondary_theorem_hypotheses : Prop := divisibility_base_property → good_uniformization_hypotheses → master_axioms → approximate_eigenvector_condition → order_comparison_on_ball → irreducible_component_condition → finite_chart_decomposition → main_property_bundle

end almost_complex_lattice_automorphic.G
