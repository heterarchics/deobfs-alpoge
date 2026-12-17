import Proofs.dynamical_system_quotients
import Proofs.order_weight_cocycle_props
import Proofs.discriminant_height_main

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open Order adelic_structure

def monodromy_group_property {X Z : Type} [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X) (σ : ℂ → X)
    (P : G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 → P g

def row_op_closed_property {G T : Type} [Group G] [MulAction G T] (c : T → T → ℝ) (m : ℝ) (g : G) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, c t (g ^ l • b) = c t b + l * m

def periodic_integral_bound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.valid_branch_chart → valid_polarization_structure G π C.Ω → derivative_bound_structure G C π c w μ a u → 0 < l →
  Continuous x → ContDiff ℝ 1 η → (∀ θ, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → Function.Periodic x l →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 → row_op_closed_property c m g) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def asymptotic_sum_bound_monodromy_covering_lifts : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.valid_branch_chart → valid_polarization_structure G π C.Ω → derivative_bound_structure G C π c w μ a u → C.chart_parametrization_condition β e σ r₀ →
  (∀ i, monodromy_group_property G π (σ i) (row_op_closed_property c (m i))) → (∀ c, b = some c → c ∈ cons_zero_extend C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |circle_integral_of_form (fun t => ⇑(∑ᶠ x ∈ C.fiber_of_p (scaled_y0 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.degree_2 * circle_integral_of_form (fun t v => √(weighted_graph_laplacian (fun t => ∑ᶠ x ∈ C.fiber_of_p (scaled_y0 t), w x) t) * ‖v‖) b r

def sum_magnitude_bound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), one_dim_setup G C π c s L →
  C.log_asymptotic_bound L δ → C.chart_parametrization_condition β e σ r₀ → (∀ i, monodromy_group_property G π (σ i) (row_op_closed_property c (m i))) → |∑ i, m i| ≤ 2 * δ

def covering_space_index_bound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (ψ L : X → ℝ), C.valid_branch_chart →
  valid_polarization_structure G π C.Ω → bounded_antisymmetric_cocycle c → (∀ (g : G) s t, c (g • s) (g • t) = c s t) → C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L →
  growth_bound_condition_order_weight_and_properties C π s L → (∃ t ∉ cons_zero_extend C, nonvanishing_on_chart C π s (scaled_y0 t)) →
  (∀ σ a, C.power_series_interpolation_condition σ → log_growth_condition_height_bound_conjectures_3 σ ψ a → monodromy_group_property G π σ (row_op_closed_property c (-a))) → C.frame_degree ψ ≤ 2 * C.frame_degree L

def coherent_sheaf_section_nonvanishing : Prop := ∀ (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (i k : ℕ) (V : structure_with_polynomial_data (A.finite_intermediate_fields i) k)
  (L : A.finite_intermediate_fields i → ℝ) (c : ℝ), V.connected_branch_chart → V.is_difference_of_basis_elements L → 0 < c →
  (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.borel_step h)).bounded_function_subalgebra (L ∘ A.borel_step h))) →
    ∃ f : A.Z → ℂ, growth_bound_condition_order_weight_and_properties V Quotient.mk'' f L ∧ ∃ z, Quotient.mk'' z ∈ V.Ω ∧ f z ≠ 0

def local_lift_punctured_disk : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (σ : ℂ → X) (r : ℝ), valid_polarization_structure G π univ → ContinuousOn σ (ball 0 r \ {0}) →
  monodromy_group_property G π σ (· = 1) → ∃ τ : ℂ → Z, ContinuousOn τ (ball 0 r \ {0}) ∧ ∀ s, π (τ s) = σ s

def continuous_lift_convex_open : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ℂ → X) (O W : Set ℂ), valid_polarization_structure G π univ → IsOpen O → Convex ℝ O → W ⊆ O →
  (∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) → ContinuousOn x W → (∀ h ∈ O \ W, monodromy_group_property G π (fun s => x (h + s)) (· = 1)) →
    IsPreconnected W ∧ ∀ w z, π z = x w → ∃ τ : ℂ → Z, ContinuousOn τ W ∧ τ w = z ∧ ∀ s, π (τ s) = x s

def homotopy_endpoint_continuity : Prop := ∀ (P X Z : Type) [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
  (π : Z → X) (W : Set (P × ℂ)) (τ : P × ℂ → Z), IsCoveringMap π → IsOpen W → ContinuousOn (π ∘ τ) W →
  (∀ p, (p, 0) ∈ W ∧ (p, 1) ∈ W ∧ IsPreconnected {l | (p, l) ∈ W} ∧ ContinuousOn (fun l => τ (p, l)) {l | (p, l) ∈ W}) →
  Continuous (fun p => τ (p, 0)) → Continuous fun p => τ (p, 1)

def lift_multidisk_convex : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : lifting_data_valuation_ring_axioms n → X) (O : Set (lifting_data_valuation_ring_axioms n)) (h : lifting_data_valuation_ring_axioms n → ℂ), valid_polarization_structure G π univ → IsOpen O → Convex ℝ O →
  DifferentiableOn ℂ h O → ContinuousOn x {ζ ∈ O | h ζ ≠ 0} → (∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
    monodromy_group_property G π (fun s => x (ζ + s • v)) (· = 1)) → IsPreconnected {ζ ∈ O | h ζ ≠ 0} ∧
    ∀ ζ z, π z = x ζ → ∃ τ : lifting_data_valuation_ring_axioms n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ ζ = z ∧ ∀ ξ, π (τ ξ) = x ξ

def admissible_analytic_path {X : Type} {n : ℕ} (T : local_data_structure_discriminant_height_main X n) (ζ : ℂ → lifting_data_valuation_ring_axioms n) : Prop :=
  AnalyticAt ℂ ζ 0 ∧ ζ 0 ∈ ball T.c (2 * T.r) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ T.image_subring

def monomial_order_formula : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (T : local_data_structure_discriminant_height_main X n) (θ : X → ℝ)
  (a : Fin n → ℕ) (ζ : ℂ → lifting_data_valuation_ring_axioms n), U.connected_branch_chart → T.is_valid_path U → T.filtration_isomorphic θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → admissible_analytic_path T ζ →
    U.power_series_interpolation_condition (T.ι ∘ ζ) ∧ log_growth_condition_height_bound_conjectures_3 (T.ι ∘ ζ) θ (-∑ i, a i * analyticOrderNatAt (fun s => ζ s i) 0)

def tube_covering_factorization : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (T : Fin N → local_data_structure_discriminant_height_main X n),
  U.connected_branch_chart → ratio_set_condition U T → ∃ h, U.polynomial_growth_holomorphic h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ σ, U.power_series_interpolation_condition σ →
    (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (σ s) ≠ 0) →
      ∃ γ ζ, admissible_analytic_path (T γ) ζ ∧ ζ 0 ∈ closedBall (T γ).c (T γ).r ∧ σ =ᶠ[𝓝[≠] 0] (T γ).ι ∘ ζ

def local_conjugacy_near_point : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (A : dynamical_system_data X) (T : local_data_structure_discriminant_height_main X n)
  (θ : X → ℝ) (a : Fin n → ℕ), U.connected_branch_chart → T.is_valid_path U → T.filtration_isomorphic θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → A.trivial_order_condition U θ →
  ∀ h_q ∈ ball T.c (2 * T.r), ∃ ρ > (0 : ℝ), ∃ m : (Fin n → ℕ) → A.G, ∀ ζ, admissible_analytic_path T ζ → ζ 0 ∈ ball h_q ρ →
    A.subadditive_monotone_function_weight_system_pairing_2 (T.ι ∘ ζ) (IsConj (m fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0))

def tube_covering_divisor_property : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (A : dynamical_system_data X)
  (T : Fin N → local_data_structure_discriminant_height_main X n) (θ : X → ℝ) (a : Fin N → Fin n → ℕ), U.connected_branch_chart → ratio_set_condition U T →
  (∀ γ, (T γ).filtration_isomorphic θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) → A.trivial_order_condition U θ → A.order_growth_condition U θ

def tube_covering_kappa_Lambda_property : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (A : dynamical_system_data X)
  (T : Fin N → local_data_structure_discriminant_height_main X n) (θ κ Λ : X → ℝ) (a : Fin N → Fin n → ℕ), U.connected_branch_chart → ratio_set_condition U T → ContinuousOn κ U.Ω →
  ContinuousOn Λ U.Ω → (∀ γ, ((T γ).filtration_isomorphic θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).has_log_norm_bound Λ ∧
    (T γ).filtration_isomorphic κ fun ζ => (T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ) → A.trivial_order_condition U θ → A.sublevel_set_inclusion U κ Λ

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
