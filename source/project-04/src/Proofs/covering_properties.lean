import Proofs.fiber_integral_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

def covering_basic_properties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart →
  ContinuousOn U.p U.Ω ∧ (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.fiber_of_p ξ).ncard = U.max_fiber_cardinality) ∧
  (∀ O : Set (complex_vector_main_multivariable_approximation n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ σ : Fin U.max_fiber_cardinality → complex_vector_main_multivariable_approximation n → X, (∀ i, U.local_section O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.fiber_of_p ξ)) ∧
  (∀ O σ, U.local_section O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) ∧
  (∀ f : X → ℂ, U.holomorphic_on_chart f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.local_section O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x ∧
    DifferentiableOn ℂ (f ∘ σ) O) ∧
  (∀ f, U.holomorphic_on_chart f → ContinuousOn f U.Ω) ∧
  (IsPreconnected U.Ω → ∀ f, U.holomorphic_on_chart f → (∃ x ∈ U.Ω, f x ≠ 0) → U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} ∧
    volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0) ∧
  ∀ x ∈ U.Ω, structure_with_polynomial_data.connected_branch_chart ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def covering_measure_properties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart →
  (T2Space U.Ω ∧ SecondCountableTopology U.Ω ∧ LocallyCompactSpace U.Ω ∧
    ∀ [MeasurableSpace U.Ω] [BorelSpace U.Ω], ∃ μ : Measure U.Ω, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) →
        (Measurable fun ξ => ∑' x : U.fiber_of_p ξ, g x) ∧ U.top_val g = ∫⁻ x, g x.1 ∂μ) ∧
  (∀ w : X → ℝ≥0∞, ContinuousOn w U.Ω → (Submodule.span ℂ (U.degree_submodule w) : Set (X → ℂ)) = U.degree_submodule w) ∧
  (∀ φ : X → ℝ, (Submodule.span ℂ (U.cauchy_bounded_distance φ) : Set (X → ℂ)) = U.cauchy_bounded_distance φ) ∧
  U.top_val (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤

def dual_map_properties : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : structure_with_polynomial_data X n)
  (π : X' → X) (d : ℕ), U.valid_branch_chart → U.degree_d_covering π d → (U.pull π).valid_branch_chart ∧ (U.pull π).max_fiber_cardinality = d * U.max_fiber_cardinality ∧
  (∀ f, U.holomorphic_on_chart f → (U.pull π).holomorphic_on_chart (f ∘ π)) ∧ (∀ f, U.polynomial_growth_holomorphic f → (U.pull π).polynomial_growth_holomorphic (f ∘ π)) ∧
  (∀ B, U.vertical_independent B → (U.pull π).vertical_independent (B ∘ π)) ∧ (∀ φ, U.HasGoodLimit φ → (U.pull π).HasGoodLimit (φ ∘ π)) ∧
  (∀ f, (U.pull π).holomorphic_on_chart f → U.holomorphic_on_chart fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∧
  (∀ g : X' → ℝ≥0∞, (U.pull π).top_val g = U.top_val fun x => ∑' z : π ⁻¹' {x}, g z) ∧
  (∀ V J, 0 < d → U.graded_automorphism V J → (∀ f, (U.pull π).polynomial_growth_holomorphic f → (V.pull π).polynomial_growth_holomorphic f) →
    (U.pull π).graded_automorphism (V.pull π) (J ∘ π)) ∧
  ∀ (X'' : Type) [TopologicalSpace X''] (ϖ : X'' → X') (e : ℕ), (U.pull π).degree_d_covering ϖ e → U.degree_d_covering (π ∘ ϖ) (e * d)

def covering_slice_properties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)), U.valid_branch_chart →
  (∀ᵐ a : complex_vector_main_multivariable_approximation (n + 1), (U.slice a).Δ ≠ 0) ∧ ∀ a, (U.slice a).Δ ≠ 0 → (U.slice a).valid_branch_chart ∧ (U.slice a).max_fiber_cardinality = U.max_fiber_cardinality ∧
    (∀ f, U.holomorphic_on_chart f → (U.slice a).holomorphic_on_chart f) ∧ (∀ f, U.polynomial_growth_holomorphic f → (U.slice a).polynomial_growth_holomorphic f) ∧
    (∀ B, U.vertical_independent B → (U.slice a).vertical_independent B) ∧ (U.slice a).Le U.α (U.slice a).α ∧ (U.slice a).Le (U.slice a).α U.α

def covering_linear_substitution_properties : Prop := ∀ n : ℕ, (random_matrix_product_filter n).NeBot ∧ (∀ᶠ L in random_matrix_product_filter n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1) ∧
  (∀ O : Set (complex_vector_main_multivariable_approximation (n + 1)), IsOpen O → O.Nonempty → ∃ᶠ L in random_matrix_product_filter n, ∃ s : ℂ, L.1 + s • L.2 ∈ O) ∧
  (∀ (X : Type) (C : structure_with_polynomial_data X 1), C.line_chart (0, 1) = C) ∧
  (∀ (X : Type) (U : structure_with_polynomial_data X (n + 2)) (a : complex_vector_main_multivariable_approximation (n + 2)) (L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1)), (U.slice a).line_chart L =
    U.line_chart (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)), U.valid_branch_chart → ∀ᶠ L in random_matrix_product_filter n,
    (U.line_chart L).valid_branch_chart ∧ (U.line_chart L).max_fiber_cardinality = U.max_fiber_cardinality ∧ (∀ f, U.holomorphic_on_chart f → (U.line_chart L).holomorphic_on_chart f) ∧
    (∀ f, U.polynomial_growth_holomorphic f → (U.line_chart L).polynomial_growth_holomorphic f) ∧ (∀ B, U.vertical_independent B → (U.line_chart L).vertical_independent B) ∧
    (∀ φ, U.HasGoodLimit φ → (U.line_chart L).HasGoodLimit φ) ∧ (U.line_chart L).Le U.α (U.line_chart L).α ∧ (U.line_chart L).Le (U.line_chart L).α U.α

def covering_analytic_extension : Prop := ∀ (n : ℕ) (O : Set (complex_vector_main_multivariable_approximation n)) (h f : complex_vector_main_multivariable_approximation n → ℂ), IsOpen O → DifferentiableOn ℂ h O →
  O ⊆ closure {ξ ∈ O | h ξ ≠ 0} → DifferentiableOn ℂ f {ξ ∈ O | h ξ ≠ 0} →
  (∀ ξ ∈ O, ∃ r > 0, ∫⁻ z in ball ξ r ∩ {ξ ∈ O | h ξ ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) →
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f {ξ ∈ O | h ξ ≠ 0}

def covering_algebraic_closure_properties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.polynomial_growth_holomorphic fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.polynomial_growth_holomorphic f → U.polynomial_growth_holomorphic g → U.polynomial_growth_holomorphic (f + g) ∧ U.polynomial_growth_holomorphic (f * g)) ∧
  (∀ f g, U.polynomial_growth_holomorphic f → EqOn f g U.Ω → U.polynomial_growth_holomorphic g) ∧
  (∀ f, U.polynomial_growth_holomorphic f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.fiber_of_p ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) ∧
  (∀ f, U.polynomial_growth_holomorphic f → (∀ x ∈ U.Ω, f x ≠ 0) → U.polynomial_growth_holomorphic f⁻¹) ∧
  U.vertical_independent 0 ∧ U.vertical_independent U.α ∧ (∀ B B', U.vertical_independent B → U.vertical_independent B' → U.vertical_independent (B + B')) ∧
  ∀ φ, U.HasGoodLimit φ → ContinuousOn φ U.Ω ∧
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖)

def covering_local_bound_estimate : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (ι : Type) [Fintype ι]
  (f : ι → X → ℂ) (m : ℕ) (poly_family : complex_vector_main_multivariable_approximation n) (r b : ℝ), U.valid_branch_chart → (∀ i, f i ∈ U.cauchy_bounded_distance ((m : ℝ) • U.α)) → 0 < r →
  (∀ ξ ∈ closedBall poly_family r, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∑ᶠ x ∈ U.fiber_of_p ξ, le_sq_bound f x ≤ b) →
    ∀ ξ, ∑ᶠ x ∈ U.fiber_of_p ξ, le_sq_bound f x ≤ b * max 1 (‖ξ - poly_family‖ / r) ^ (2 * m)

def weighted_bound_with_powers : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (ι : Type) [Finite ι]
  (B : ι → X → ℝ), U.valid_branch_chart → (∀ i, U.HasGoodLimit (B i)) → ∃ E c : ℕ, ∀ φ ∈ Submodule.span ℝ (range B), ∀ f ∈ U.adjoin_element_reduction_mod_p φ,
    (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.cauchy_bounded_distance (φ + (c : ℝ) • U.α)

def vanishing_order_bound_height_bound_conjectures_3 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (A : Submodule ℂ (X → ℂ))
  (ξ : complex_vector_main_multivariable_approximation n), U.valid_branch_chart → MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ f ∈ A, U.holomorphic_on_chart f) →
    ∃ l : A →ₗ[ℂ] (Fin (U.max_fiber_cardinality * (μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.fiber_of_p ζ,
      ‖f.1 x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def chart_growth_and_finiteness : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart →
  (∀ m : ℕ, dim (U.cauchy_bounded_distance ((m : ℝ) • U.α)) ≤ U.max_fiber_cardinality * (m + n).choose n) ∧ ∀ φ, U.HasGoodLimit φ →
    Module.Finite ℂ (Submodule.span ℂ (U.adjoin_element_reduction_mod_p φ)) ∧ Module.Finite ℂ (Submodule.span ℂ (U.cauchy_bounded_distance φ)) ∧
    (∀ f ∈ U.adjoin_element_reduction_mod_p φ ∪ U.cauchy_bounded_distance φ, U.polynomial_growth_holomorphic f) ∧ U.cauchy_bounded_distance φ ⊆ U.adjoin_element_reduction_mod_p (φ + (n + 1 : ℝ) • U.α) ∧
    ∃ C : ℝ, ∀ s ≥ (1 : ℝ), (dim (U.adjoin_element_reduction_mod_p (s • φ)) : ℝ) ≤ C * s ^ n

def chart_compatibility_under_jacobian : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : structure_with_polynomial_data X n) (J : X → ℂ), U.connected_branch_chart →
  U.graded_automorphism V J → V.connected_branch_chart ∧ (∀ B, U.vertical_independent B → V.vertical_independent B) ∧ (∀ φ, U.HasGoodLimit φ → V.HasGoodLimit φ) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.degree_d_covering π d → V.degree_d_covering π d ∧
    (∀ f, (U.pull π).holomorphic_on_chart f → (V.pull π).holomorphic_on_chart f) ∧ (∀ f, (U.pull π).polynomial_growth_holomorphic f → (V.pull π).polynomial_growth_holomorphic f) ∧
    (∀ g : X' → ℝ≥0∞, ContinuousOn g (π ⁻¹' V.Ω) → (V.pull π).top_val g = (U.pull π).top_val fun z => ‖J (π z)‖ₑ ^ 2 * g z) ∧
    ∀ φ : X' → ℝ, ContinuousOn φ (π ⁻¹' U.Ω) →
      (∀ f ∈ (V.pull π).adjoin_element_reduction_mod_p φ, ∃ g ∈ (U.pull π).adjoin_element_reduction_mod_p φ, ∀ z ∈ π ⁻¹' V.Ω, g z = f z * J (π z)) ∧
      (∀ f ∈ (V.pull π).cauchy_bounded_distance φ, ∃ g ∈ (U.pull π).cauchy_bounded_distance φ, EqOn g f (π ⁻¹' V.Ω)) ∧
      dim ((V.pull π).adjoin_element_reduction_mod_p φ) = dim ((U.pull π).adjoin_element_reduction_mod_p φ) ∧ dim ((V.pull π).cauchy_bounded_distance φ) = dim ((U.pull π).cauchy_bounded_distance φ)

def structure_with_polynomial_data.Indep {X ι : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (f : ι → X → ℂ) (h : X → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) Q ≠ 0

def local_chart_refinement : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (g : X → ℂ), U.connected_branch_chart →
  U.polynomial_growth_holomorphic g → (∃ x ∈ U.Ω, g x ≠ 0) → (∃ V, U.graded_automorphism V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, g x ≠ 0) ∧
  ∀ (f : Fin n → X → ℂ) (h : X → ℂ), (∀ i, U.polynomial_growth_holomorphic (f i)) → U.polynomial_growth_holomorphic h → U.Indep f h →
    ∃ V J, U.graded_automorphism V J ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 ∧ ∀ i, V.p x i = f i x / h x

def coordinate_jacobian_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (ι : Type) [Fintype ι]
  (W : ι → X → ℂ) (a : ι) (b : Fin n → ι), U.connected_branch_chart → (∀ i, U.polynomial_growth_holomorphic (W i)) → U.Indep (W ∘ b) (W a) →
    ∃ (V : structure_with_polynomial_data X n) (J h : X → ℂ) (C : ℝ), U.graded_automorphism V J ∧ U.polynomial_growth_holomorphic h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      le_sq_bound W x ≤ C * (‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x))) ∧ ‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ≤ C * le_sq_bound W x

def branch_map (β : Option ℂ) (e : ℕ) (s : ℂ) : ℂ := β.elim (s ^ e)⁻¹ fun b => b + s ^ e

def punctured_disk (e : ℕ) (r : ℝ) : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ ^ e < r}

def structure_with_polynomial_data.chart_parametrization_condition {X ι : Type} [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (r : ℝ) : Prop := 0 < r ∧
  (∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ‖b‖ + r < r⁻¹ ∧
    ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') C.Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖) ∧
  (∀ i, 0 < e i ∧ (∀ b, β i = some b → MvPolynomial.eval (fun _ => b) C.Δ = 0) ∧ ContinuousOn (σ i) (punctured_disk (e i) r) ∧
    ∀ s ∈ punctured_disk (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = branch_map (β i) (e i) s) ∧
  ∀ x ∈ C.Ω, (r⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r) →
    ∃! z : ι × ℂ, z.2 ∈ punctured_disk (e z.1) r ∧ σ z.1 z.2 = x

def log_growth_condition_height_bound_conjectures_3 {X : Type} (σ : ℂ → X) (φ : X → ℝ) (a : ℝ) : Prop :=
  ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s) - a * Real.log (‖s‖ ^ 2)| ≤ c

def one_dim_chart_parametrizable : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1), C.valid_branch_chart →
  ∃ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.chart_parametrization_condition β e σ r

def one_dim_chart_analytic_properties : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r →
  (∀ f i, C.holomorphic_on_chart f → DifferentiableOn ℂ (f ∘ σ i) (punctured_disk (e i) r)) ∧
  (∀ f, C.holomorphic_on_chart f → (C.polynomial_growth_holomorphic f ↔ ∀ i, MeromorphicAt (f ∘ σ i) 0)) ∧
  (∀ φ i, C.is_difference_of_basis_elements φ → ∃ a : ℤ, log_growth_condition_height_bound_conjectures_3 (σ i) φ a) ∧ (∀ φ i, C.HasGoodLimit φ → ∃ a, log_growth_condition_height_bound_conjectures_3 (σ i) φ a) ∧
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, log_growth_condition_height_bound_conjectures_3 (σ i) φ (a i)) → C.log_asymptotic_bound φ (-∑ i, a i)) ∧
  (∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.max_fiber_cardinality) ∧
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.top_val (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in punctured_disk (e i) (r / 2), g (σ i s) * ‖deriv (branch_map (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def degree_functional_properties : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1), C.valid_branch_chart →
  (∀ φ δ, C.log_asymptotic_bound φ δ → C.quotient_index φ = δ) ∧ C.quotient_index C.α = C.max_fiber_cardinality ∧
  (∀ f, C.polynomial_growth_holomorphic f → (∀ x ∈ C.Ω, f x ≠ 0) → C.quotient_index (fun x => Real.log (‖f x‖ ^ 2)) = 0) ∧
  (∀ B, C.vertical_independent B → 0 ≤ C.quotient_index B) ∧ ∀ φ, C.HasGoodLimit φ → C.log_asymptotic_bound φ (C.quotient_index φ) ∧
    (∀ c : ℝ, C.quotient_index (c • φ) = c * C.quotient_index φ) ∧
    (∀ ψ, C.HasGoodLimit ψ → C.quotient_index (φ + ψ) = C.quotient_index φ + C.quotient_index ψ ∧ (C.Le φ ψ → C.quotient_index φ ≤ C.quotient_index ψ)) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), C.degree_d_covering π d →
      (C.pull π).quotient_index (φ ∘ π) = d * C.quotient_index φ

end bounded_height_framework.height_bound_conjectures_2
