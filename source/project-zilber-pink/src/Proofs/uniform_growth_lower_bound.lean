import Proofs.iterated_derivative_taylor
import Proofs.exponential_decay_covering
import Proofs.analytic_derivations_independence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z
open Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal proportional_entries_from)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)

def field_data_tuple (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ], (vec_2 D.n ℝ → κ → ℂ) → Finset (Finset κ) → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] θ 𝒯 k, D.Base 3 θ 𝒯 → (∀ i, D.symplectic_change_of_basis 3 k fun y => θ y i) → P D κ θ 𝒯 k
def uniform_growth_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (a : D.cone_data_approximation_admissibility), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, preserves_structure D.L D.y₀ γ → multiplicative_action_instance γ y ∈ a.set →
  ‖multiplicative_action_instance γ y‖ ≤ C * (1 + ‖y‖)
def lub_bound_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (f : ι → vec_2 D.n ℝ → ℂ) (a : D.cone_data_approximation_admissibility), 0 < M →
  (∀ i, D.symplectic_change_of_basis M (k i) (f i)) → (∀ y ∈ D.X, ∃ i, f i y ≠ 0) → ∃ C : ℝ, ∀ y ∈ a.set, Real.exp (-(C * (1 + ‖y‖))) ≤ ∑ i, ‖f i y‖
def implies_growth_from_lower_bound : Prop := lub_bound_property → uniform_growth_bound → exponential_decay_bound_transcendence_main_hypotheses
def implies_main_from_growth : Prop := F.theta_abelian_variety_heights → finite_covering_exists → uniform_growth_bound → exponential_decay_bound_transcendence_main_hypotheses → iterative_auxiliary_existence
def prop_holds_diophantine_approximation_and_covering_11 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (e : ℕ) (u : D.tag_of 3 → ℝ), Summable u ∧
  ∀ y ∈ D.X, ∀ γ : D.tag_of 3, inner_product_of_Z_up D (multiplicative_action_instance γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def idempotent_exists : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y₁, D.compatible_tau_lie U y₁ → ∀ y ∈ D.shifted_set U y₁, ∃ t, uniformly_expressible_family D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧
  ∀ x ∈ D.shifted_set U y₁, t *ᵥ x ∈ D.shifted_set U y₁
def analytic_det_one : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D) t, uniformly_expressible_family D t → ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v ∧
  (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).det * D.twisted_determinant (t.map ofReal) (c.pt v) = 1
def row_at_label {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {s i ρ ρ' : ℕ} (g : Fin ρ → sq_matrix D.n ℂ) (P : Fin ρ' → MvPolynomial (Fin c.N) ℂ)
    (σ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i ≃ Fin ρ ⊕ Fin ρ') (z : algebraic_element s → algebraic_element c.N) (μ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i) : algebraic_element s → ℂ :=
  Sum.elim (fun a w => D.twisted_determinant (g a) (c.pt (z w))) (fun b w => eval (z w) (P b)) (σ μ)
def matrix_decomposition_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D) U y₁, D.compatible_tau_lie U y₁ → ∃ (ρ : ℕ) (g : Fin ρ → sq_matrix D.n ℂ),
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.shifted_set U y₁, ∑ a, b a * D.twisted_determinant (g a) x = 0) → b = 0) ∧ ∀ s i ρ' (σ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i ≃ Fin ρ ⊕ Fin ρ') P,
    ∃ (C : ℝ) (e : ℕ), ∀ y ∈ D.shifted_set U y₁, ∃ t, uniformly_expressible_family D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧ ∀ z w A (x : ℝ), AnalyticAt ℂ z w →
      AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.shifted_set U y₁) → 1 ≤ x →
      (∀ j, iterated_derivative_norm_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₁ j) w x) →
        ‖taylor_determinant A (row_at_label c g P σ z) w‖ ^ 2 ≤ C * inner_product_of_Z_up D y * x ^ e
def polynomial_growth_in_theta : Prop := field_data_tuple fun D _ _ θ 𝒯 k => ∀ c : ℕ, ∃ C : ℝ, ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3,
  product_norm_ratio_sum D θ 𝒯 y * ((1 + ‖multiplicative_action_instance γ y‖) * (1 + ‖θ y‖ ^ 2 * inner_product_of_Z_up D y ^ k)) ^ c ≤ C
def local_analytic_chart_bound : Prop := field_data_tuple fun D κ _ θ 𝒯 _ => ∀ (c : chart_data_structure D), ∀ v₁ ∈ c.Ω, ∃ (ε : ℝ) (e : ℕ), 0 < ε ∧ ∀ t r, uniformly_expressible_family D t →
  r = ε * product_norm_ratio_sum D θ 𝒯 (t *ᵥ c.pt v₁) ^ e → ∃ (i₀ : κ) (I : Fin c.N → κ), r ≤ 1 ∧ (∀ i, ‖proportional_entries_from θ i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖proportional_entries_from θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
def equivalence_invariance_statement : Prop := field_data_tuple fun D κ _ θ 𝒯 _ => ∀ (c : chart_data_structure D), ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (C : ℝ), 0 < q ∧ ∀ t, uniformly_expressible_family D t →
  ∃ (α : sq_matrix D.n ℚ) (i₀ : κ), character_span_and_polynomial_separation D q α ∧ (∀ j, ‖proportional_entries_from θ i₀ (map_submodule_by_linear D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : algebraic_element s → Fin s → algebraic_element s) (v : algebraic_element s → algebraic_element c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, iterated_derivative_norm_bound A i (fun w' => proportional_entries_from θ i₀ (map_submodule_by_linear D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, iterated_derivative_norm_bound A i (fun w' => v w' j - v₁ j) w x') ∧ product_norm_ratio_sum D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ C * x ^ e
def strong_lift_property : Prop := def_inductive_property_over_bases fun D _ κ _ θ => ∀ (c : chart_data_structure D) c₀, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ∃ ψ : (κ → ℂ) → Fin c.N → ℂ,
  AnalyticAt ℂ ψ (proportional_entries_from θ c₀ (c.pt v)) ∧ (∀ᶠ v' in 𝓝 v, ψ (proportional_entries_from θ c₀ (c.pt v')) = v') ∧
    ∀ᶠ u in 𝓝 (proportional_entries_from θ c₀ (c.pt v)), (∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ proportional_entries_from θ c₀ x = u) → proportional_entries_from θ c₀ (c.pt (ψ u)) = u
def analytic_dependence_on_tube : Prop := def_inductive_property_over_bases fun D _ κ _ θ => ∀ (c : chart_data_structure D) s (η : κ → ℂ) (I : Fin s → κ) (z : algebraic_element s → algebraic_element c.N) c₁, ∀ p ∈ D.X, analytic_set_structure η I →
  AnalyticAt ℂ z (η ∘ I) → z (η ∘ I) = c.cd p → θ p c₁ ≠ 0 → poly_degree_bound_structure η I (fun w => proportional_entries_from θ c₁ (c.pt (z w))) (η ∘ I) →
  ∃ U, D.compatible_tau_lie U p ∧ (∀ᶠ w in 𝓝 (η ∘ I), c.pt (z w) ∈ D.shifted_set U p) ∧ ∀ (ρ : ℕ) (g : Fin ρ → sq_matrix D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 (η ∘ I), ∑ a, b a * D.twisted_determinant (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.shifted_set U p, ∑ a, b a * D.twisted_determinant (g a) x = 0
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (M : ℕ) {a : ℕ} (𝒜 : Fin a → sq_matrix D.n ℚ)
def inv_sq (c₀ : Fin (C.r M)) (x : vec_2 D.n ℝ) : Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ :=
  Sum.elim (proportional_entries_from (C.θ M) c₀ x) fun j => proportional_entries_from (C.θ 3) j.2.1 (map_submodule_by_linear D (𝒜 j.1) x) j.2.2
def filtration_pair : Prop := 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, character_span_and_polynomial_separation D q (𝒜 i) ∧ character_span_and_polynomial_separation D q (𝒜 i)⁻¹) ∧
  ∀ i, ∀ γ ∈ D.tag_of M, ∃ δ ∈ D.tag_of 3, 𝒜 i * int_vec_to_rat γ = int_vec_to_rat δ * 𝒜 i
end
def eventual_multiplication_by_coordinates : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → filtration_pair M 𝒜) ∧ ∀ α, character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i
def torus_fourier_theta_series : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M a (𝒜 : Fin a → sq_matrix D.n ℚ) (σ : ℂ ≃+* ℂ) x x' u, filtration_pair M 𝒜 → σ (C.ζ 3) = C.ζ 3 →
  σ (C.ζ M) = C.ζ M → C.is_Galois_equivariant_pair σ x x' u → congruent_mod_n M (u M) 1 → ∀ c₀ j, σ (inv_sq C M 𝒜 c₀ x j) = inv_sq C M 𝒜 c₀ x' j
def subring_containment_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M a (𝒜 : Fin a → sq_matrix D.n ℚ) c₀, filtration_pair M 𝒜 → ∀ p ∈ D.X, C.θ M p c₀ ≠ 0 →
  (∀ y ∈ local_index_type (inv_sq C M 𝒜 c₀ p), (∃ T ∈ C.𝒯 M, ∏ i ∈ T, y (.inl i) ≠ 0) → ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ inv_sq C M 𝒜 c₀ x = y) ∧
    ∀ c₁ j, C.θ 3 p c₁ ≠ 0 → IsAlgebraic (Algebra.adjoin ℚ (Set.range (proportional_entries_from (C.θ 3) c₁ p))) (inv_sq C M 𝒜 c₀ p j)
def odd_prime_quadratic_form_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M, 0 < M → 3 ∣ M → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ γ ∈ D.tag_of 3,
  ∀ (O : ValuationSubring ℂ) c₀, O.valuation (N : ℂ) = 1 → ¬ diophantine_triple_conditions C x O → C.θ M x c₀ ≠ 0 → C.θ M (multiplicative_action_instance γ x) c₀ ≠ 0 →
    (∀ b, proportional_entries_from (C.θ M) c₀ x b ∈ O ∧ O.valuation (proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance γ x) b - proportional_entries_from (C.θ M) c₀ x b) < 1) → γ ∈ D.tag_of M
def valuation_power_of_prime : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M a (𝒜 : Fin a → sq_matrix D.n ℚ), filtration_pair M 𝒜 → ∃ c : ℕ,
  ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (R : ℝ), C.monotone_predicate_le k y → p_condition C k y R → ∀ x ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ 3 y) (C.θ 3 x) → ∀ c₀,
    ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'), (∀ j, inv_sq C M 𝒜 c₀ x j ∈ k') ∧
      theta_series_lie_algebra.height_bounds_and_theta_series_approximation.normalized_log_discriminant_height_bounds_and_theta_series_approximation k' + Module.finrank ℚ k' ≤ (Module.finrank ℚ k + 2) ^ c * (R + 1)
def existence_of_interpolation_data : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), ∀ p ∈ D.X, ∀ c₁, C.θ 3 p c₁ ≠ 0 →
  ∃ (M a s : ℕ) (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ) (c₀ : Fin (C.r M)) (I : Fin s → Fin (C.r 3)), 𝒜 0 = 1 ∧ filtration_pair M 𝒜 ∧
    C.θ M p c₀ ≠ 0 ∧ analytic_set_structure (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧
    analytic_extension_bound_condition (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def main_theorem_hypotheses_to_conclusion : Prop := determinant_power_analytic_identity → nonvanishing_jacobian_condition → def_covering_existence → group_action_analytic_solution.domain_topology_conditions → group_action_analytic_solution.m_property → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property → F.theta_abelian_variety_heights → theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses → prop_holds_diophantine_approximation_and_covering_11 → analytic_det_one → matrix_decomposition_property → polynomial_growth_in_theta → equivalence_invariance_statement →
  strong_lift_property → analytic_dependence_on_tube → eventual_multiplication_by_coordinates → subring_containment_property → existence_of_interpolation_data
def secondary_main_theorem_zariski_closure_and_analytic_foundations : Prop := theta_series_lie_algebra.parametric_extension_lemma → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range → matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer → bilinear_form_shift_operator.uniform_scaling_bound → induction_scheme_ultraproduct_convergence → existence_of_interpolation_data → subring_containment_property → valuation_power_of_prime → ∀ S, degree_bound_from_log_prime S

end almost_complex_lattice_automorphic.Z
