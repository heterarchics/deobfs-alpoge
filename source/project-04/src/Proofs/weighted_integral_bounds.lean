import Proofs.measurable_fibration_lift

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate compact_support_test_function admissible_exhaustion)

def exponential_weighted_integral_nonpositive : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (φ : Y → ℝ)
  (τ : complex_vector_main_multivariable_approximation n → ℝ) (α : Y → complex_vector_main_multivariable_approximation n) (b : Y → ℂ), C.good_function_structure_probabilistic_independence_bounds → C.smooth_lift_on_base φ → smooth_bump_function C.base τ → MemLp α 2 C.μ →
  MemLp b 2 C.μ → C.ring_like_structure_on_relation α → C.is_holomorphic_pair (fun x => Real.exp (-φ x) • α x) b →
    Integrable (fun x => log_matrix_defect τ (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, log_matrix_defect τ (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0

def bounded_weighted_integral_existence : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (ψ : Y → ℝ) (c : ℝ)
  (a v : Y → complex_vector_main_multivariable_approximation n) (b : Y → ℂ), C.good_function_structure_probabilistic_independence_bounds → ContinuousOn ψ C.base_preimage → (∀ x ∈ C.base_preimage, |ψ x| ≤ c) → MemLp a 2 C.μ →
  C.is_holomorphic_pair a b → MemLp v 2 C.μ → C.ring_like_structure_on_relation v → ∃ α : Y → complex_vector_main_multivariable_approximation n, MemLp α 2 C.μ ∧ C.ring_like_structure_on_relation α ∧
    C.is_holomorphic_pair (fun x => Real.exp (-ψ x) • α x) b ∧
    ∫ x, squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x) ∂C.μ ≤ ∫ x, squared_norm_sum_main_multivariable_approximation (a x) * Real.exp (ψ x) ∂C.μ ∧
    ∫ x, shifted_pair (v x) (a x) ∂C.μ = ∫ x, shifted_pair (v x) (Real.exp (-ψ x) • α x) ∂C.μ

def pointwise_norm_inequality : Prop := ∀ (n : ℕ) (τ ψ : complex_vector_main_multivariable_approximation n → ℝ) (y v a : complex_vector_main_multivariable_approximation n) (b : ℂ) (F A L f t ε : ℝ), 0 < t → 0 < ε →
  0 ≤ F → 0 ≤ τ y → L ≤ complex_hessian_quadratic_form_main_multivariable_approximation ψ y a → f ≤ ψ y →
  (0 < A → 0 ≤ τ y * L - complex_hessian_quadratic_form_main_multivariable_approximation τ y a - ‖complex_derivative_of_real τ y a‖ ^ 2 / A →
    ‖shifted_pair v a‖ ^ 2 ≤ F * (τ y * L - complex_hessian_quadratic_form_main_multivariable_approximation τ y a - ‖complex_derivative_of_real τ y a‖ ^ 2 / A) →
      2 * ‖shifted_pair v (Real.exp (-ψ y) • a)‖ ≤
        t * (F * Real.exp (-f)) + t⁻¹ * (log_matrix_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)))) ∧
  (complex_hessian_quadratic_form_main_multivariable_approximation τ y a ≤ τ y * L + ε ^ 2 * squared_norm_sum_main_multivariable_approximation a → Real.exp (-ψ y) ≤ ε ^ 2 * Real.exp (-f) →
    2 * ‖shifted_pair v (Real.exp (-ψ y) • a)‖ ≤ t⁻¹ * log_matrix_defect τ ψ y a 0 + (t⁻¹ * ε ^ 2 + ε) * (squared_norm_sum_main_multivariable_approximation a * Real.exp (-ψ y)) +
      ε * (squared_norm_sum_main_multivariable_approximation v * Real.exp (-f)))

def cauchy_schwarz_integral_bound : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (φ F : Y → ℝ)
  (τ A : complex_vector_main_multivariable_approximation n → ℝ) (v : Y → complex_vector_main_multivariable_approximation n), C.good_function_structure_probabilistic_independence_bounds → admissible_exhaustion C.base → C.smooth_nonneg_potential φ → ContDiffOn ℝ ∞ τ C.base →
  ContinuousOn A C.base → (∀ y ∈ C.base, 0 < τ y ∧ 0 < A y) → C.compatible_shift_sequences v →
  Integrable (fun x => F x * Real.exp (-φ x)) C.μ → (∀ x ∈ C.base_preimage, 0 ≤ F x ∧ ∀ a,
    0 ≤ τ (C.p x) * C.tag_of φ x a - complex_hessian_quadratic_form_main_multivariable_approximation τ (C.p x) a - ‖complex_derivative_of_real τ (C.p x) a‖ ^ 2 / A (C.p x) ∧ ‖shifted_pair (v x) a‖ ^ 2 ≤
      F x * (τ (C.p x) * C.tag_of φ x a - complex_hessian_quadratic_form_main_multivariable_approximation τ (C.p x) a - ‖complex_derivative_of_real τ (C.p x) a‖ ^ 2 / A (C.p x))) →
  ∀ a K, C.smooth_lift_on_base a → C.compactly_supported_on_base K a → ‖∫ x, shifted_pair (v x) (a x) ∂C.μ‖ ^ 2 ≤ (∫ x, F x * Real.exp (-φ x) ∂C.μ) *
    ∫ x, ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ

def weighted_l2_existence_with_local_condition : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (w : Y → ℝ)
  (v : Y → complex_vector_main_multivariable_approximation n) (M : ℝ), C.good_function_structure_probabilistic_independence_bounds → ContinuousOn w C.base_preimage → (∀ x ∈ C.base_preimage, 0 < w x) → C.smooth_lift_on_base v → 0 ≤ M →
  (∀ a K, C.smooth_lift_on_base a → C.compactly_supported_on_base K a → ‖∫ x, shifted_pair (v x) (a x) ∂C.μ‖ ^ 2 ≤ M * ∫ x, ‖C.monomial_weight a x‖ ^ 2 * w x ∂C.μ) →
    ∃ u : Y → ℂ, ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / w x) ∂C.μ ≤ ENNReal.ofReal M ∧
      ∀ O σ, C.local_section O σ → locally_integrable_adjoint_condition O (u ∘ σ) (v ∘ σ)

def integrality_condition_valuation_transcendence : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (u : Y → ℂ)
  (v : Y → complex_vector_main_multivariable_approximation n), C.good_function_structure_probabilistic_independence_bounds → C.compatible_shift_sequences v → (∀ O σ, C.local_section O σ → locally_integrable_adjoint_condition O (u ∘ σ) (v ∘ σ)) →
    ∃ u', C.valid_transition u' v ∧ u' =ᵐ[C.μ] u

def twisted_product_type : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (φ F : Y → ℝ)
  (s : complex_vector_main_multivariable_approximation n → ℝ) (v : Y → complex_vector_main_multivariable_approximation n), C.good_function_structure_probabilistic_independence_bounds → admissible_exhaustion C.base → C.smooth_nonneg_potential φ → ContDiffOn ℝ ∞ s C.base →
  (∀ y ∈ C.base, s y ≤ 0) → C.compatible_shift_sequences v → Integrable (fun x => F x * Real.exp (-φ x)) C.μ →
  (∀ x ∈ C.base_preimage, 0 ≤ F x ∧ ∀ a, 0 ≤ C.tag_of φ x a + complex_hessian_quadratic_form_main_multivariable_approximation s (C.p x) a ∧
    ‖shifted_pair (v x) a‖ ^ 2 ≤ F x * (C.tag_of φ x a + complex_hessian_quadratic_form_main_multivariable_approximation s (C.p x) a)) → ∃ u, C.valid_transition u v ∧
      ∫⁻ x, wt u (fun x => φ x - s (C.p x)) x ∂C.μ ≤ ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ)

def local_section_weighted_sum_bound : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y (n + 1))
  (a : complex_vector_main_multivariable_approximation (n + 1)) (φ : Y → ℝ) (f : Y → ℂ), C.good_function_structure_probabilistic_independence_bounds → ContinuousOn φ C.base_preimage → C.is_complex_differentiable_at a f →
  ∃ (N : Set (complex_vector_main_multivariable_approximation (n + 1))) (g : Y → ℂ), IsOpen N ∧ N ⊆ C.base ∧ (∀ z ∈ C.base, cross_rel a z = 0 → z ∈ N) ∧
    (C.mk_chart_data N).holomorphic_on_chart g ∧ (∀ x ∈ C.base_preimage, cross_rel a (C.p x) = 0 → g x = f x) ∧ ∀ z ∈ N,
      ∑' x : C.p ⁻¹' {z}, wt g φ x ≤ 3 * ∑' x : C.p ⁻¹' {pair_shift a (Fin.tail z)}, wt f φ x

def rat_lift_offset_structure : Prop := ∃ c : ℝ, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y (n + 1))
  (a : complex_vector_main_multivariable_approximation (n + 1)) (g : Y → ℂ) (ε : ℝ), C.good_function_structure_probabilistic_independence_bounds → 0 < ε → (C.mk_chart_data (C.base ∩ {z | ‖cross_rel a z‖ < ε})).holomorphic_on_chart g →
  ∃ (G : Y → ℂ) (v : Y → complex_vector_main_multivariable_approximation (n + 1)), C.compatible_shift_sequences v ∧ (∀ u, C.valid_transition u v → C.holomorphic_on_chart fun x => G x - cross_rel a (C.p x) * u x) ∧
    ∀ x ∈ C.base_preimage, ‖G x‖ ≤ ‖g x‖ ∧ (cross_rel a (C.p x) = 0 → G x = g x) ∧ (ε ≤ ‖cross_rel a (C.p x)‖ → G x = 0 ∧ v x = 0) ∧
      ∀ w, ‖shifted_pair (v x) w‖ ^ 2 ≤
        c / ε ^ 2 * ‖g x‖ ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (ε ^ 2 + ‖cross_rel a z‖ ^ 2)) (C.p x) w

def weighted_integral_approximation_on_epsilon_ball : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (φ : Y → ℝ) (g : Y → ℂ) (ε : ℝ) (M : ℝ≥0), C.good_function_structure_probabilistic_independence_bounds → admissible_exhaustion C.base →
  C.smooth_nonneg_potential φ → 0 < ε → ε ≤ 1 → (C.mk_chart_data (C.base ∩ {z | ‖cross_rel a z‖ < ε})).holomorphic_on_chart g →
  ∫⁻ x in C.p ⁻¹' (C.base ∩ {z | ‖cross_rel a z‖ < ε}), wt g (φ + C.α) x ∂C.μ ≤ ENNReal.ofReal (ε ^ 2) * M →
    ∃ F, C.holomorphic_on_chart F ∧ (∀ x ∈ C.base_preimage, cross_rel a (C.p x) = 0 → F x = g x) ∧
      ∫⁻ x, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * M

def weighted_integral_approximation_on_compact_set : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (B : Set (complex_vector_main_multivariable_approximation (n + 1))) (φ : Y → ℝ) (f : Y → ℂ) (M : ℝ≥0), C.good_function_structure_probabilistic_independence_bounds →
  admissible_exhaustion B → IsCompact (closure B) → closure B ⊆ C.base → C.smooth_nonneg_potential φ → C.is_complex_differentiable_at a f →
  C.fiber_sum_integral a (wt f (φ + C.α)) ≤ M → ∃ F, (C.mk_chart_data B).holomorphic_on_chart F ∧ (∀ x, C.p x ∈ B → cross_rel a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * M

def vitali_convergence : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (F : ℕ → Y → ℂ),
  C.good_function_structure_probabilistic_independence_bounds → (∀ x ∈ C.base_preimage, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
    ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.holomorphic_on_chart G ∧ ∀ x ∈ C.base_preimage, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))

def finite_places_bijection : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n)
  (B : ℕ → Set (complex_vector_main_multivariable_approximation n)) (φ : ℕ → Y → ℝ) (F : ℕ → Y → ℂ) (M : ℝ≥0∞), C.good_function_structure_probabilistic_independence_bounds → Monotone B → (∀ k, IsOpen (B k)) →
  ⋃ k, B k = C.base → (∀ k, ContinuousOn (φ k) C.base_preimage) → Antitone φ → M < ⊤ →
  (∀ k, (C.mk_chart_data (B k)).holomorphic_on_chart (F k) ∧ ∫⁻ x in C.p ⁻¹' B k, wt (F k) (φ k) x ∂C.μ ≤ M) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.holomorphic_on_chart G ∧ (∀ x ∈ C.base_preimage, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))) ∧
    ∫⁻ x, ⨆ k, wt G (φ k) x ∂C.μ ≤ M

def polynomial_base_weighted_approximation : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (Δ : MvPolynomial (Fin (n + 1)) ℂ) (φ : ℕ → Y → ℝ) (f : Y → ℂ) (M : ℝ≥0),
  C.good_function_structure_probabilistic_independence_bounds → C.base = {ξ | MvPolynomial.eval ξ Δ ≠ 0} → (∀ k, C.smooth_nonneg_potential (φ k)) → Antitone φ → C.is_complex_differentiable_at a f →
  (∀ k, C.fiber_sum_integral a (wt f (φ k + C.α)) ≤ M) → ∃ F, C.holomorphic_on_chart F ∧ (∀ x ∈ C.base_preimage, cross_rel a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x, ⨆ k, wt F (φ k + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * M

def extended_scheme_height_properties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) [MeasurableSpace U.Ω] [BorelSpace U.Ω],
  U.valid_branch_chart → ∃ C : measurable_fibration_structure U.Ω n, C.good_function_structure_probabilistic_independence_bounds ∧ (∀ x, C.p x = U.p x) ∧ C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧
    (∀ f : X → ℂ, U.holomorphic_on_chart f ↔ C.holomorphic_on_chart fun x => f x) ∧
    ∀ g : X → ℝ≥0∞, (Measurable fun x : U.Ω => g x) → U.top_val g = ∫⁻ x, g x ∂C.μ

def slice_compatibility_with_chart : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) [MeasurableSpace U.Ω]
  (C : measurable_fibration_structure U.Ω (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)), (∀ x, C.p x = U.p x) →
    (∀ f : X → ℂ, (U.slice a).holomorphic_on_chart f → C.is_complex_differentiable_at a fun x => f x) ∧
    ∀ (g : U.Ω → ℝ≥0∞) (g' : X → ℝ≥0∞), (∀ x : U.Ω, g x ≤ g' x) → C.fiber_sum_integral a g ≤ (U.slice a).top_val g'

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
