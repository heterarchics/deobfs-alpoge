import Proofs.smooth_bump_adjoint

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation minimal_poly_product complex_holomorphic_derivative standard_basis_vector_main_multivariable_approximation compact_support_test_function admissible_exhaustion)

structure open_cover_compatible_family (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → lifting_data_valuation_ring_axioms n
  sec : Y → lifting_data_valuation_ring_axioms n → Y
  base : Set (lifting_data_valuation_ring_axioms n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace open_cover_compatible_family
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : open_cover_compatible_family Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def image_subring : Set Y := C.p ⁻¹' C.base

def restrict_embedding_to_smaller_subalgebra (B : Set (lifting_data_valuation_ring_axioms n)) : open_cover_compatible_family Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def smooth_homogeneous (f : Y → E) : Prop := ∀ x ∈ C.image_subring, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def monodromy_around_circle (f : Y → ℂ) : Prop := ∀ x ∈ C.image_subring, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def tag_of (φ : Y → ℝ) (x : Y) (v : lifting_data_valuation_ring_axioms n) : ℝ := complex_hessian_quadratic_form_main_multivariable_approximation (φ ∘ C.sec x) (C.p x) v

def pulled_back_tangent (u : Y → ℂ) (x : Y) : lifting_data_valuation_ring_axioms n := braid_vector (u ∘ C.sec x) (C.p x)

def monomial_weight (a : Y → lifting_data_valuation_ring_axioms n) (x : Y) : ℂ := matrix_vector_bilinear_form (a ∘ C.sec x) (C.p x)

def smooth_nonneg_potential (φ : Y → ℝ) : Prop := C.smooth_homogeneous φ ∧ ∀ x ∈ C.image_subring, ∀ v, 0 ≤ C.tag_of φ x v

def global_zeta_properties (v : Y → lifting_data_valuation_ring_axioms n) : Prop := ∀ x ∈ C.image_subring, ∃ g : lifting_data_valuation_ring_axioms n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ braid_vector g ξ = v (C.sec x ξ)

def valid_transition (u : Y → ℂ) (v : Y → lifting_data_valuation_ring_axioms n) : Prop := C.smooth_homogeneous u ∧ ∀ x ∈ C.image_subring, C.pulled_back_tangent u x = v x

def compactly_supported_on_base (K : Set (lifting_data_valuation_ring_axioms n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.image_subring, C.p x ∉ K → f x = 0

def lift (O : Set (lifting_data_valuation_ring_axioms n)) (σ : lifting_data_valuation_ring_axioms n → Y) (θ : lifting_data_valuation_ring_axioms n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + squared_norm_sum_main_multivariable_approximation (C.p x))

def fiber_sum_integral (C : open_cover_compatible_family Y (n + 1)) (a : lifting_data_valuation_ring_axioms (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {pair_shift a η}, g x

variable [TopologicalSpace Y]

def local_section (O : Set (lifting_data_valuation_ring_axioms n)) (σ : lifting_data_valuation_ring_axioms n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def bounded_orbit_point (O : Set (lifting_data_valuation_ring_axioms n)) {d : ℕ} (σ : Fin d → lifting_data_valuation_ring_axioms n → Y) : Prop :=
  (∀ i, C.local_section O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure good_function_structure_probabilistic_independence_bounds : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.image_subring, (∃ O, C.local_section O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → lifting_data_valuation_ring_axioms n → Y), C.bounded_orbit_point O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def ring_like_structure_on_relation (v : Y → lifting_data_valuation_ring_axioms n) : Prop := ∀ O σ, C.local_section O σ → skew_adjoint_condition_main_implication_framework O (v ∘ σ) 0

def is_holomorphic_pair (a : Y → lifting_data_valuation_ring_axioms n) (b : Y → ℂ) : Prop := ∀ O σ, C.local_section O σ → divergence_type_condition O (a ∘ σ) (b ∘ σ)

def is_complex_differentiable_at (C : open_cover_compatible_family Y (n + 1)) (a : lifting_data_valuation_ring_axioms (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.local_section O σ → DifferentiableOn ℂ (fun η => f (σ (pair_shift a η))) (pair_shift a ⁻¹' O)

structure manifold_structure : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.restrict_embedding_to_smaller_subalgebra B).good_function_structure_probabilistic_independence_bounds
  sec_eq_self : ∀ x ∈ C.image_subring, C.sec x (C.p x) = x
  sec_vanishing : ∀ x ∈ C.image_subring, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.image_subring ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  lintegral_tsum_ite_eq_change_of_vars : ∀ O σ, C.local_section O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.local_section O σ → C.local_section O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.smooth_homogeneous f →
    ContinuousOn f C.image_subring ∧ ∀ O σ, C.local_section O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : lifting_data_valuation_ring_axioms n → E), ∀ x ∈ C.image_subring, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  V_smoothness_transfer : ∀ f, C.monodromy_around_circle f → C.smooth_homogeneous f ∧ (∀ x ∈ C.image_subring, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.local_section O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (lifting_data_valuation_ring_axioms n)) (σ : lifting_data_valuation_ring_axioms n → Y) (θ : lifting_data_valuation_ring_axioms n → E),
    C.local_section O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.smooth_homogeneous (C.lift O σ θ) ∧ C.compactly_supported_on_base (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.image_subring,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure measure_structure_fiber_bundle_lifts_and_structures : Prop where
  h_measure_vanishing : ∀ᵐ x ∂C.μ, x ∈ C.image_subring
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.image_subring → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → lifting_data_valuation_ring_axioms n → Y), IsOpen O → C.bounded_orbit_point O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  ae_iff_and_integral_change_of_vars : ∀ O σ, C.local_section O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  lintegral_tsum_ite_eq_change_of_vars : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (lifting_data_valuation_ring_axioms n)) (σ : lifting_data_valuation_ring_axioms n → Y) (g : Y → E),
    C.local_section O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.image_subring → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.compactly_supported_on_base K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.restrict_embedding_to_smaller_subalgebra W).μ

structure differential_operator_structure : Prop where
  exact : ∀ v, C.global_zeta_properties v → C.smooth_homogeneous v ∧ C.ring_like_structure_on_relation v
  pulled_back_tangent : ∀ u, C.smooth_homogeneous u → C.global_zeta_properties (C.pulled_back_tangent u) ∧ ∀ K, C.compactly_supported_on_base K u → C.compactly_supported_on_base K (C.pulled_back_tangent u)
  monomial_weight : ∀ a, C.smooth_homogeneous a → C.smooth_homogeneous (C.monomial_weight a) ∧ C.is_holomorphic_pair a (C.monomial_weight a) ∧ ∀ K, C.compactly_supported_on_base K a → C.compactly_supported_on_base K (C.monomial_weight a)
  linear : ∀ (a a' : Y → lifting_data_valuation_ring_axioms n) (c : ℂ), C.smooth_homogeneous a → C.smooth_homogeneous a' → C.smooth_homogeneous (a + a') ∧ C.smooth_homogeneous (c • a) ∧
    ∀ x ∈ C.image_subring, C.monomial_weight (a + a') x = C.monomial_weight a x + C.monomial_weight a' x ∧ C.monomial_weight (c • a) x = c * C.monomial_weight a x
  tag_of : ∀ (φ : Y → ℝ) (κ : lifting_data_valuation_ring_axioms n → ℝ), C.smooth_homogeneous φ → ContDiffOn ℝ ∞ κ C.base → C.smooth_homogeneous (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.image_subring, ∀ v, C.tag_of (fun x => φ x + κ (C.p x)) x v = C.tag_of φ x v + complex_hessian_quadratic_form_main_multivariable_approximation κ (C.p x) v

end open_cover_compatible_family

def holds_free_lattice_evaluation (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, open_cover_compatible_family Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : open_cover_compatible_family Y n), C.good_function_structure_probabilistic_independence_bounds → P C

def germ_factorization_property : Prop := holds_free_lattice_evaluation open_cover_compatible_family.manifold_structure

def measure_axiom_holds : Prop := holds_free_lattice_evaluation open_cover_compatible_family.measure_structure_fiber_bundle_lifts_and_structures

def bundled_prop_structure_with_evaluation_and_reduction : Prop := holds_free_lattice_evaluation open_cover_compatible_family.differential_operator_structure

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
