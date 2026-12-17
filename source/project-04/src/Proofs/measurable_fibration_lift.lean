import Proofs.smooth_bump_adjoint

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate compact_support_test_function admissible_exhaustion)

structure measurable_fibration_structure (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → complex_vector_main_multivariable_approximation n
  sec : Y → complex_vector_main_multivariable_approximation n → Y
  base : Set (complex_vector_main_multivariable_approximation n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace measurable_fibration_structure
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : measurable_fibration_structure Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def base_preimage : Set Y := C.p ⁻¹' C.base

def mk_chart_data (B : Set (complex_vector_main_multivariable_approximation n)) : measurable_fibration_structure Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def smooth_lift_on_base (f : Y → E) : Prop := ∀ x ∈ C.base_preimage, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def holomorphic_on_chart (f : Y → ℂ) : Prop := ∀ x ∈ C.base_preimage, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def tag_of (φ : Y → ℝ) (x : Y) (v : complex_vector_main_multivariable_approximation n) : ℝ := complex_hessian_quadratic_form_main_multivariable_approximation (φ ∘ C.sec x) (C.p x) v

def pulled_back_tangent (u : Y → ℂ) (x : Y) : complex_vector_main_multivariable_approximation n := braid_vector (u ∘ C.sec x) (C.p x)

def monomial_weight (a : Y → complex_vector_main_multivariable_approximation n) (x : Y) : ℂ := matrix_vector_bilinear_form (a ∘ C.sec x) (C.p x)

def smooth_nonneg_potential (φ : Y → ℝ) : Prop := C.smooth_lift_on_base φ ∧ ∀ x ∈ C.base_preimage, ∀ v, 0 ≤ C.tag_of φ x v

def compatible_shift_sequences (v : Y → complex_vector_main_multivariable_approximation n) : Prop := ∀ x ∈ C.base_preimage, ∃ g : complex_vector_main_multivariable_approximation n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ braid_vector g ξ = v (C.sec x ξ)

def valid_transition (u : Y → ℂ) (v : Y → complex_vector_main_multivariable_approximation n) : Prop := C.smooth_lift_on_base u ∧ ∀ x ∈ C.base_preimage, C.pulled_back_tangent u x = v x

def compactly_supported_on_base (K : Set (complex_vector_main_multivariable_approximation n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.base_preimage, C.p x ∉ K → f x = 0

def lift (O : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Y) (θ : complex_vector_main_multivariable_approximation n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + squared_norm_sum_main_multivariable_approximation (C.p x))

def fiber_sum_integral (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {pair_shift a η}, g x

variable [TopologicalSpace Y]

def local_section (O : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def is_local_section_tuple (O : Set (complex_vector_main_multivariable_approximation n)) {d : ℕ} (σ : Fin d → complex_vector_main_multivariable_approximation n → Y) : Prop :=
  (∀ i, C.local_section O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure good_function_structure_probabilistic_independence_bounds : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.base_preimage, (∃ O, C.local_section O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → complex_vector_main_multivariable_approximation n → Y), C.is_local_section_tuple O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def ring_like_structure_on_relation (v : Y → complex_vector_main_multivariable_approximation n) : Prop := ∀ O σ, C.local_section O σ → skew_adjoint_condition_main_implication_framework O (v ∘ σ) 0

def is_holomorphic_pair (a : Y → complex_vector_main_multivariable_approximation n) (b : Y → ℂ) : Prop := ∀ O σ, C.local_section O σ → divergence_type_condition O (a ∘ σ) (b ∘ σ)

def is_complex_differentiable_at (C : measurable_fibration_structure Y (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.local_section O σ → DifferentiableOn ℂ (fun η => f (σ (pair_shift a η))) (pair_shift a ⁻¹' O)

structure manifold_structure : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.mk_chart_data B).good_function_structure_probabilistic_independence_bounds
  sec_eq_self : ∀ x ∈ C.base_preimage, C.sec x (C.p x) = x
  sec_vanishing : ∀ x ∈ C.base_preimage, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.base_preimage ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  lintegral_tsum_ite_eq_change_of_vars : ∀ O σ, C.local_section O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.local_section O σ → C.local_section O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.smooth_lift_on_base f →
    ContinuousOn f C.base_preimage ∧ ∀ O σ, C.local_section O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : complex_vector_main_multivariable_approximation n → E), ∀ x ∈ C.base_preimage, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  V_smoothness_transfer : ∀ f, C.holomorphic_on_chart f → C.smooth_lift_on_base f ∧ (∀ x ∈ C.base_preimage, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.local_section O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Y) (θ : complex_vector_main_multivariable_approximation n → E),
    C.local_section O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.smooth_lift_on_base (C.lift O σ θ) ∧ C.compactly_supported_on_base (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.base_preimage,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure measure_structure_fiber_bundle_lifts_and_structures : Prop where
  h_measure_vanishing : ∀ᵐ x ∂C.μ, x ∈ C.base_preimage
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.base_preimage → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → complex_vector_main_multivariable_approximation n → Y), IsOpen O → C.is_local_section_tuple O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  ae_iff_and_integral_change_of_vars : ∀ O σ, C.local_section O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  lintegral_tsum_ite_eq_change_of_vars : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Y) (g : Y → E),
    C.local_section O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.base_preimage → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.compactly_supported_on_base K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.mk_chart_data W).μ

structure differential_operator_structure : Prop where
  exact : ∀ v, C.compatible_shift_sequences v → C.smooth_lift_on_base v ∧ C.ring_like_structure_on_relation v
  pulled_back_tangent : ∀ u, C.smooth_lift_on_base u → C.compatible_shift_sequences (C.pulled_back_tangent u) ∧ ∀ K, C.compactly_supported_on_base K u → C.compactly_supported_on_base K (C.pulled_back_tangent u)
  monomial_weight : ∀ a, C.smooth_lift_on_base a → C.smooth_lift_on_base (C.monomial_weight a) ∧ C.is_holomorphic_pair a (C.monomial_weight a) ∧ ∀ K, C.compactly_supported_on_base K a → C.compactly_supported_on_base K (C.monomial_weight a)
  linear : ∀ (a a' : Y → complex_vector_main_multivariable_approximation n) (c : ℂ), C.smooth_lift_on_base a → C.smooth_lift_on_base a' → C.smooth_lift_on_base (a + a') ∧ C.smooth_lift_on_base (c • a) ∧
    ∀ x ∈ C.base_preimage, C.monomial_weight (a + a') x = C.monomial_weight a x + C.monomial_weight a' x ∧ C.monomial_weight (c • a) x = c * C.monomial_weight a x
  tag_of : ∀ (φ : Y → ℝ) (κ : complex_vector_main_multivariable_approximation n → ℝ), C.smooth_lift_on_base φ → ContDiffOn ℝ ∞ κ C.base → C.smooth_lift_on_base (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.base_preimage, ∀ v, C.tag_of (fun x => φ x + κ (C.p x)) x v = C.tag_of φ x v + complex_hessian_quadratic_form_main_multivariable_approximation κ (C.p x) v

end measurable_fibration_structure

def holds_free_lattice_evaluation (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, measurable_fibration_structure Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : measurable_fibration_structure Y n), C.good_function_structure_probabilistic_independence_bounds → P C

def manifold_axiom_holds_main_implication_framework : Prop := holds_free_lattice_evaluation measurable_fibration_structure.manifold_structure

def measure_axiom_holds : Prop := holds_free_lattice_evaluation measurable_fibration_structure.measure_structure_fiber_bundle_lifts_and_structures

def differential_operator_axiom_holds : Prop := holds_free_lattice_evaluation measurable_fibration_structure.differential_operator_structure

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
