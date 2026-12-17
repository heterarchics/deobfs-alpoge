import Proofs.cohomological_height_bound
import Proofs.multiplicity_chart_invariance
import Proofs.fiberwise_integral_finiteness
import Proofs.liouville_chart_bounds
import Proofs.formal_smoothness_transcendence

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

section
variable {X Y : Type} [TopologicalSpace X] {n : ℕ}

def structure_with_polynomial_data.comp (U : structure_with_polynomial_data X n) (x : X) : structure_with_polynomial_data X n := ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def structure_with_polynomial_data.vanishes_at_least_order (U : structure_with_polynomial_data X n) (f : X → ℂ) (x : X) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝[U.Ω] x, ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ μ

def structure_with_polynomial_data.combinatorial_structure_probabilistic_independence_bounds_2 (U : structure_with_polynomial_data X (n + 1)) (c : ℕ) (x : X) (μ : ℕ) : Prop := ∃ c' : ℕ, ∀ l : ℕ,
  ∃ F : Fin ((l * μ + n).choose (n + 1)) → X → ℂ, (∀ i, F i ∈ U.cauchy_bounded_distance (((l * c + c' : ℕ) : ℝ) • U.α)) ∧
    ∀ a : Fin ((l * μ + n).choose (n + 1)) → ℂ, U.vanishes_at_least_order (∑ i, a i • F i) x (l * μ) → a = 0

def structure_with_polynomial_data.pair_def (U : structure_with_polynomial_data X n) (c : ℕ) (x : X) (μ : ℕ) : Set X :=
  {z ∈ U.Ω | ∀ f ∈ U.cauchy_bounded_distance ((c : ℝ) • U.α), U.vanishes_at_least_order f x μ → f z = 0}

def structure_with_polynomial_data.denominator_clearing_pair_valuation_construction (U : structure_with_polynomial_data X n) (c : ℕ) : Prop :=
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.cauchy_bounded_distance ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.fiber_of_p (U.p x₀), x ≠ x₀ → f x = 0

def subtype_fst_proj {W B : Type} (a : Y → B) (b : W → B) (z : {z : Y × W // a z.1 = b z.2}) : Y := z.1.1

end

namespace Core

structure core_hypotheses_bundle : Prop where
  bound_x_minus_y : valuation_dimension_and_covering_bounds.dimension_bound_under_perturbation
  dim_bound_pullback : valuation_dimension_and_covering_bounds.dimension_bound_under_pullback
  valuation_dim_covering_bounds : valuation_dimension_and_covering_bounds.multiplicity_characterization
  valuation_dim_implication : valuation_dimension_and_covering_bounds.multiplicity_properties
  mult_chart_invariance : valuation_dimension_and_covering_bounds.multiplicity_chart_invariance
  common : valuation_dimension_and_covering_bounds.good_configuration_one_point_action_gl_transform
  pullback_multiplicity_2 : valuation_dimension_and_covering_bounds.pullback_multiplicity_bound
  h_weight_limit : valuation_dimension_and_covering_bounds.weight_asymptotic_limit_existence
  chord_slope_val_bound : valuation_dimension_and_covering_bounds.volume_derivative_inequality
  scaled_volume_lower_bound : valuation_dimension_and_covering_bounds.scaled_volume_lower_bound_valuation_dimension_and_covering_bounds
  evaluation : valuation_dimension_and_covering_bounds.char_p_evaluation_identity
  orbit_eventually_not_proportional : valuation_dimension_and_covering_bounds.squarefree_value_density
  volume_approx_scaling : valuation_dimension_and_covering_bounds.volume_approximation_by_scaling
  monotone_along_ray_2 : valuation_dimension_and_covering_bounds.monotone_along_ray
  volume_monotonicity_lipschitz_2 : valuation_dimension_and_covering_bounds.volume_monotonicity_lipschitz
  dual : valuation_dimension_and_covering_bounds.Dual
  lowerBound : valuation_dimension_and_covering_bounds.submeanish_property
  limit : valuation_dimension_and_covering_bounds.finite_places_bijection
  distance_p1X_2L : submodule_generation_predicate.exp_dominance_condition
  cond_implication : noetherian_fiberwise_analysis.filtration_characterization
  shifted_filtration_dimension_formula_height_bound_conjectures_3 : noetherian_fiberwise_analysis.shifted_filtration_dimension_formula_noetherian_fiberwise_analysis
  existence_of_subalgebra_and_chart_height_bound_conjectures_3 : adelic_structure.existence_of_subalgebra_and_chart_discriminant_height_main
  aux_monotonicity : adelic_structure.axiom_jacobian_criterion

def uniform_bump_existence : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c : ℕ, ∀ (X : Type) [TopologicalSpace X]
  (U : structure_with_polynomial_data X n), U.valid_branch_chart → U.Δ = Δ → U.denominator_clearing_pair_valuation_construction c

def graded_valuation_witt_vectors : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart → ∀ x ∈ U.Ω,
  (∀ f, U.holomorphic_on_chart f → ∃ q : MvPolynomial (Fin n) ℂ, U.vanishes_at_least_order (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ) ∧
  (∀ q : MvPolynomial (Fin n) ℂ, U.vanishes_at_least_order (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ) ∧
  ∀ A : Submodule ℂ (X → ℂ), (∀ f ∈ A, U.holomorphic_on_chart f) → ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ f, l f = 0 → U.vanishes_at_least_order f.1 x μ

def zero_set_finiteness : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart → U.denominator_clearing_pair_valuation_construction c →
  ∀ x ∈ U.Ω, (∀ ξ, (U.pair_def c x μ ∩ U.fiber_of_p ξ).ncard ≤ (μ + n - 1).choose n) ∧ ∃ (r : ℕ) (g : Fin r → X → ℂ),
    (∀ i, g i ∈ U.cauchy_bounded_distance ((c : ℝ) • U.α) ∧ U.vanishes_at_least_order (g i) x μ) ∧ U.pair_def c x μ = {z ∈ U.Ω | ∀ i, g i z = 0}

def ideal_membership_gives_nullstellensatz : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (g : Fin r → X → ℂ), U.valid_branch_chart →
  (∀ i, U.polynomial_growth_holomorphic (g i)) → ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} ∧
    ∀ Q ∈ I, ∃ a : Fin r → X → ℂ, (∀ i, U.holomorphic_on_chart (a i)) ∧ ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z

def extension_field : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u : Fin n → K) (i : Fin n), IsTranscendenceBasis ℂ ![u i] ∧
      IntermediateField.adjoin ℂ (range u) = ⊤ ∧ MvPolynomial.aeval u Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.aeval u Q = 0

def infinite_variety_implies_continuous_curve : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (C : structure_with_polynomial_data Y 1) (γ : Y → complex_vector_main_multivariable_approximation n) (i : Fin n), C.connected_branch_chart ∧ Continuous γ ∧
      (∀ l, C.polynomial_growth_holomorphic fun y => γ y l) ∧ ∀ y, γ y i = C.p y 0 ∧ MvPolynomial.eval (γ y) Δ ≠ 0 ∧
        ∀ Q ∈ I, MvPolynomial.eval (γ y) Q = 0

def covering_map_fiber_count_transfer : Prop := ∀ (k d : ℕ) (Y W B : Type) [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  (C : structure_with_polynomial_data Y k) (a : Y → B) (b : W → B) (O : Set B), Continuous a → MapsTo a C.Ω O → IsCoveringMapOn b O →
    IsCoveringMapOn (subtype_fst_proj a b) C.Ω ∧ ((∀ t ∈ O, (b ⁻¹' {t}).encard = d) → C.degree_d_covering (subtype_fst_proj a b) d)

def approximation_nonconstant_eventual_complexity : Prop := ∀ (n N : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : dynamical_system_data X) (U : structure_with_polynomial_data X n)
  (C : structure_with_polynomial_data Y 1) (ι : Y → X), A.constant_pullback U → C.connected_branch_chart → Continuous ι → MapsTo ι C.Ω U.Ω →
  (∀ i, C.polynomial_growth_holomorphic fun y => U.p (ι y) i) → (¬ ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ) → ∀ᶠ j in atTop,
    ∀ z ∈ (C.pull (subtype_fst_proj ι (A.proj j))).Ω, N < ((C.pull (subtype_fst_proj ι (A.proj j))).comp z).max_fiber_cardinality

def infinite_variety_pullback_nonvanishing : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U : structure_with_polynomial_data X n)
  (I : Ideal (MvPolynomial (Fin n) ℂ)), U.valid_branch_chart → A.constant_pullback U →
  {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite → ∀ᶠ j in atTop,
    ∀ (r : ℕ) (g : Fin r → A.orbit_quotient_type j → ℂ), (∀ i, (U.pull (A.proj j)).polynomial_growth_holomorphic (g i)) →
      (∀ ξ, {z ∈ (U.pull (A.proj j)).fiber_of_p ξ | ∀ i, g i z = 0}.ncard ≤ N) → ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧
        (∀ Q ∈ I, MvPolynomial.eval ξ Q = 0) ∧ ∀ z ∈ (U.pull (A.proj j)).fiber_of_p ξ, ∃ i, g i z ≠ 0

def nonarchimedean_coefficient_bounds : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U : structure_with_polynomial_data X n) (z : A.Z),
  U.valid_branch_chart → A.constant_pullback U → (∀ j, (U.pull (A.proj j)).denominator_clearing_pair_valuation_construction c) → A.π z ∈ U.Ω →
    ∃ j, ((U.pull (A.proj j)).pair_def c (Quotient.mk'' z) μ).Finite

def local_nullstellensatz_with_denominator : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (g : Fin r → X → ℂ), U.valid_branch_chart →
  (∀ i, U.polynomial_growth_holomorphic (g i)) → {z ∈ U.Ω | ∀ i, g i z = 0}.Finite → ∀ x ∈ U.Ω, ∃ (e : ℕ) (u : MvPolynomial (Fin n) ℂ),
    MvPolynomial.eval (U.p x) u ≠ 0 ∧ ∀ k, ∃ a : Fin r → X → ℂ, (∀ i, U.holomorphic_on_chart (a i)) ∧
      ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) u * (U.p z k - U.p x k) ^ e = ∑ i, a i z * g i z

def ideal_power_span_degree_bound : Prop := ∀ (n r e l T : ℕ) (g : Fin r → MvPolynomial (Fin n) ℂ) (J : Ideal (MvPolynomial (Fin n) ℂ)),
  Ideal.span (range g) ^ l ≤ J → (∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (range g) ⊔ J) → n * e ≤ T → ∀ q,
    ∃ q' ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧
      h = s * ∏ i, g i ^ β i}, q - q' ∈ J

def core_approximation_spaces : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)), U.valid_branch_chart →
  U.denominator_clearing_pair_valuation_construction c → ∀ x ∈ U.Ω, (U.pair_def c x μ).Finite → U.combinatorial_structure_probabilistic_independence_bounds_2 c x μ ∧ (U.comp x).combinatorial_structure_probabilistic_independence_bounds_2 c x μ

def positive_volume_order_set_image : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U : structure_with_polynomial_data X (n + 1)), U.connected_branch_chart →
  A.constant_pullback U → ∃ c : ℕ, ∀ μ : ℕ, ∃ (i : ℕ) (z : A.orbit_quotient_type i), A.proj i z ∈ U.Ω ∧ volume ((U.p ∘ A.proj i) ''
    {w ∈ ((U.pull (A.proj i)).comp z).Ω | ((U.pull (A.proj i)).comp z).combinatorial_structure_probabilistic_independence_bounds_2 c w μ}) ≠ 0

def interpolation_dimension_inequality : Prop := ∀ (n c μ t r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (Λ : X → ℝ)
  (x : Fin r → X), U.connected_branch_chart → U.HasGoodLimit Λ → 0 < t → (∀ i, x i ∈ U.Ω ∧ U.combinatorial_structure_probabilistic_independence_bounds_2 c (x i) (t * μ) ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.cauchy_bounded_distance ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.vanishes_at_least_order σ (x j) (k * μ)) →
    r * μ ^ (n + 1) ≤ U.atom_2 (Λ + (c / t : ℝ) • U.α)

def separated_points_volume_bound : Prop := ∀ (n c μ t : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (Λ : X → ℝ), U.connected_branch_chart →
  U.HasGoodLimit Λ → 0 < μ → 0 < t → volume (U.p '' {w ∈ U.Ω | U.combinatorial_structure_probabilistic_independence_bounds_2 c w (t * μ)}) ≠ 0 → ∃ (r : ℕ) (x : Fin r → X),
    Function.Injective x ∧ (∀ i, x i ∈ U.Ω) ∧ r * μ ^ (n + 1) ≤ U.atom_2 (Λ + (c / t : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.cauchy_bounded_distance ((k : ℝ) • Λ), (∀ i, U.vanishes_at_least_order σ (x i) (k * μ)) → σ = 0

def interpolation_extension_bound : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (x : Fin r → X),
  U.connected_branch_chart → Function.Injective x → (∀ i, x i ∈ U.Ω) → ∃ (V : structure_with_polynomial_data X (n + 1)) (χ : X → ℝ),
    U.graded_automorphism V 1 ∧ V.p = U.p ∧ V.is_difference_of_basis_elements χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.HasGoodLimit Λ → ∀ f ∈ V.cauchy_bounded_distance (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.cauchy_bounded_distance Λ, EqOn g f V.Ω ∧ ∀ i, U.vanishes_at_least_order g (x i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.degree_d_covering π d → U.HasGoodLimit L →
      dim ((U.pull π).cauchy_bounded_distance (L ∘ π)) ≤ dim ((V.pull π).cauchy_bounded_distance ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * (μ + n).choose (n + 1))

def complex_structure_derivation_valuation_complex : Prop := ∀ (n c μ t i : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U : structure_with_polynomial_data X (n + 1)) (ψ : X → ℝ)
  (V : structure_with_polynomial_data (A.orbit_quotient_type i) (n + 1)) (L : A.orbit_quotient_type i → ℝ), A.height_bounded_by U ψ → V.connected_branch_chart → MapsTo (A.proj i) V.Ω U.Ω →
  V.p = U.p ∘ A.proj i → V.HasGoodLimit (ψ ∘ A.proj i) → V.is_difference_of_basis_elements L → 0 < μ → 0 < t →
  volume (V.p '' {w ∈ V.Ω | V.combinatorial_structure_probabilistic_independence_bounds_2 c w (t * μ)}) ≠ 0 → ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    (dim ((V.pull (A.borel_step h)).cauchy_bounded_distance (L ∘ A.borel_step h)) : ℝ) ≤ (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) /
      μ ^ (n + 1) * V.atom_2 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • V.α) + η)

def minimal_prime_specialization : Prop := ∀ (n i : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U : structure_with_polynomial_data X (n + 1))
  (z : A.orbit_quotient_type i), U.connected_branch_chart → A.proj i z ∈ U.Ω → ∃ r : ℕ, r ≤ (A.N i).index ∧ ∀ φ, U.HasGoodLimit φ →
    r * ((U.pull (A.proj i)).comp z).atom_2 (φ ∘ A.proj i) ≤ (U.pull (A.proj i)).atom_2 (φ ∘ A.proj i) ∧ ∀ j (h : i ≤ j),
      dim ((U.pull (A.proj j)).cauchy_bounded_distance (φ ∘ A.proj j)) ≤
        r * dim ((((U.pull (A.proj i)).comp z).pull (A.borel_step h)).cauchy_bounded_distance (φ ∘ A.proj j))

def iterated_splitting : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U : structure_with_polynomial_data X (n + 1)) (ψ L : X → ℝ),
  U.connected_branch_chart → A.height_bounded_by U ψ → A.constant_pullback U → U.HasGoodLimit ψ → U.is_difference_of_basis_elements L → ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    ((n + 1).factorial * dim ((U.pull (A.proj j)).cauchy_bounded_distance (L ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.atom_2 (L - (1 / 2 : ℝ) • ψ) + η)

def core_nevanlinna_type_inequality : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (κ θ : X → ℝ) (m : ℝ), C.valid_branch_chart →
  C.is_difference_of_basis_elements κ → C.HasGoodLimit θ → 0 < m → (∀ σ a, C.modular_equation_condition σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) →
    log_growth_condition_height_bound_conjectures_3 σ θ a → a = 0 ∨ a ≤ -m) → C.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - θ x / m))) < ⊤ →
    C.quotient_index κ - 2 * C.quotient_index θ / m ≤ 2 * C.defect_of_curve

def kahler_differential_main : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U V : structure_with_polynomial_data X (n + 1)) (J : X → ℂ)
  (κ θ : X → ℝ), U.connected_branch_chart → U.is_difference_of_basis_elements κ → U.is_difference_of_basis_elements θ → A.order_growth_condition U θ →
  (∀ ε > (0 : ℝ), U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤) → U.graded_automorphism V J → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, ∀ᶠ L in random_matrix_product_filter n,
      (A.N j).index * (n * V.max_fiber_cardinality + (V.limit_valuation κ - η)) ≤ 2 * ((V.pull (A.proj j)).line_chart L).defect_of_curve

def is_convex_comb_tag : Prop := ∀ (n m M : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U V : structure_with_polynomial_data X (n + 1))
  (ψ κ θ : X → ℝ) (v : ℤ × ℤ × ℤ), A.one_dim_setup U ψ κ θ m → U.equiv_structure V (U.matrix_patch ((m : ℝ) • ψ) κ v) → ∀ η > (0 : ℝ),
  ∃ R : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k * V.max_fiber_cardinality + (n * V.max_fiber_cardinality + (V.limit_valuation κ - η)) / 2 ≤ (fwdDiff 1)^[n] R k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (n + 1) * V.max_fiber_cardinality - (2 * n + 4) * k ^ n * ((n + 1) * V.limit_valuation U.α) ≤ (n + 1).factorial * R k) ∧
    ∀ k ≤ M, (n + 1).factorial * R k ≤ U.atom_2 (κ + (k : ℝ) • U.matrix_patch ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η

def scaling_estimate : Prop := ∀ (n c l : ℕ) (X : Type) [TopologicalSpace X] (U V' : structure_with_polynomial_data X (n + 1)) (Λ : X → ℝ),
  U.connected_branch_chart → U.HasGoodLimit Λ → U.compatible_shift_sequences Λ c → 0 < l → U.equiv_structure V' ((l : ℝ) • Λ) →
    ∃ V, U.equiv_structure V (Λ + (c + 1 : ℝ) • U.α) ∧ V'.max_fiber_cardinality / l ^ (n + 1) + (c + 1) * ((n + 1) * V'.limit_valuation U.α / l ^ n) ≤ V.max_fiber_cardinality

def core_main_implication_chain : Prop := entropy_admissibility → core_hypotheses_bundle → bump_function_estimate → uniform_bump_existence

def core_hypothesis_to_conclusion_analytic_approximation_and_vanishing_2 : Prop := entropy_admissibility → graded_valuation_witt_vectors

def core_two_hypotheses_to_conclusion : Prop := entropy_admissibility → graded_valuation_witt_vectors → zero_set_finiteness

def core_hypothesis_to_intermediate : Prop := entropy_admissibility → ideal_membership_gives_nullstellensatz

def core_alternative_implication : Prop := core_hypotheses_bundle → extension_field → infinite_variety_implies_continuous_curve

def core_three_hypotheses_to_conclusion : Prop := entropy_admissibility → dual_subfield_closure → covering_map_fiber_count_transfer → approximation_nonconstant_eventual_complexity

def core_six_hypotheses_to_conclusion : Prop := entropy_admissibility → dual_subfield_closure → admissible_axioms → infinite_variety_implies_continuous_curve → covering_map_fiber_count_transfer → approximation_nonconstant_eventual_complexity → infinite_variety_pullback_nonvanishing

def core_six_hypotheses_to_conclusion_alt : Prop := entropy_admissibility → dual_subfield_closure → zero_set_finiteness → ideal_membership_gives_nullstellensatz → infinite_variety_pullback_nonvanishing → nonarchimedean_coefficient_bounds

def core_intermediate_to_conclusion : Prop := ideal_membership_gives_nullstellensatz → local_nullstellensatz_with_denominator

def core_five_hypotheses_to_conclusion_analytic_approximation_and_vanishing_3 : Prop := entropy_admissibility → graded_valuation_witt_vectors → zero_set_finiteness → local_nullstellensatz_with_denominator → ideal_power_span_degree_bound → core_approximation_spaces

def core_prop_5_premise_chain : Prop := entropy_admissibility → dual_subfield_closure → uniform_bump_existence → nonarchimedean_coefficient_bounds → core_approximation_spaces → positive_volume_order_set_image

def prop_n_analytic_approximation_and_vanishing : Prop := entropy_admissibility → core_hypotheses_bundle → interpolation_dimension_inequality

def prop_o_transcendence_height_bounds_3 : Prop := entropy_admissibility → core_hypotheses_bundle → interpolation_dimension_inequality → separated_points_volume_bound

def prop_interpolation_extension_bound_chain : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → graded_valuation_witt_vectors → interpolation_extension_bound

def prop_star : Prop := entropy_admissibility → core_hypotheses_bundle → dual_subfield_closure → separated_points_volume_bound → interpolation_extension_bound → complex_structure_derivation_valuation_complex

def core_prop_3_premise_chain : Prop := entropy_admissibility → core_hypotheses_bundle → dual_subfield_closure → minimal_prime_specialization

def prop_deep : Prop := entropy_admissibility → core_hypotheses_bundle → dual_subfield_closure → positive_volume_order_set_image → complex_structure_derivation_valuation_complex → minimal_prime_specialization → iterated_splitting

def core_prop_2_premise_chain_alt : Prop := entropy_admissibility → core_hypotheses_bundle → core_nevanlinna_type_inequality

def prop_d_hypothesis_chain : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → core_hypotheses_bundle → dual_subfield_closure → admissible_axioms → core_nevanlinna_type_inequality → kahler_differential_main

def prop_6_premise_chain : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → core_hypotheses_bundle → dual_subfield_closure → iterated_splitting → kahler_differential_main → is_convex_comb_tag

def prop_e_hypothesis_chain : Prop := entropy_admissibility → core_hypotheses_bundle → scaling_estimate

def prop_4_premise_chain_alt : Prop := entropy_admissibility → core_hypotheses_bundle → is_convex_comb_tag → scaling_estimate → main_theorem_statement_height_bound_conjectures_3_2

structure conjunction_bundle_main_implication_framework : Prop where
  field_extension_property_implication_valuation_transcendence_main_3 : extension_field
  fiber_count_transfer : covering_map_fiber_count_transfer
  ideal_power_span_degree_bound_2 : ideal_power_span_degree_bound
  h_main_implication_2 : core_main_implication_chain
  taylor : core_hypothesis_to_conclusion_analytic_approximation_and_vanishing_2
  zero_set_finiteness_2 : core_two_hypotheses_to_conclusion
  core_hyp_to_intermediate : core_hypothesis_to_intermediate
  core_alt_implication : core_alternative_implication
  h_three_to_conclusion : core_three_hypotheses_to_conclusion
  uncovered : core_six_hypotheses_to_conclusion
  poly_sub_lift_rel : core_six_hypotheses_to_conclusion_alt
  primary : core_intermediate_to_conclusion
  analytic_approx_vanishing : core_five_hypotheses_to_conclusion_analytic_approximation_and_vanishing_3
  core_prop_5_premise : core_prop_5_premise_chain
  analytic_approx_vanishing_2 : prop_n_analytic_approximation_and_vanishing
  analytic_approximation_vanishing : prop_o_transcendence_height_bounds_3
  prop_interp_bound : prop_interpolation_extension_bound_chain
  star : prop_star
  components : core_prop_3_premise_chain
  deep : prop_deep
  core_prop_2_premise_chain_alt_2 : core_prop_2_premise_chain_alt
  main_theorem_assembly_valuation_transcendence_main : prop_d_hypothesis_chain
  between : prop_6_premise_chain
  prop_e_hypothesis_chain_2 : prop_e_hypothesis_chain
  main_theorem_statement_height_bound_conjectures_3_3 : prop_4_premise_chain_alt

theorem conjunction_bundle_main_implication_framework.top (s : conjunction_bundle_main_implication_framework) (l : entropy_admissibility) (c : full_structural_bundle_height_bound_conjectures_3) (p : bump_function_estimate) (e : core_hypotheses_bundle) (v : dual_subfield_closure) (a : admissible_axioms) :
    main_theorem_statement_height_bound_conjectures_3_2 := by
  have h_main_implication_2 := s.h_main_implication_2 l e p
  have taylor := s.taylor l
  have zero_set_finiteness_2 := s.zero_set_finiteness_2 l taylor
  have core_hyp_to_intermediate := s.core_hyp_to_intermediate l
  have core_alt_implication := s.core_alt_implication e s.field_extension_property_implication_valuation_transcendence_main_3
  have h_three_to_conclusion := s.h_three_to_conclusion l v s.fiber_count_transfer
  have uncovered := s.uncovered l v a core_alt_implication s.fiber_count_transfer h_three_to_conclusion
  have poly_sub_lift_rel := s.poly_sub_lift_rel l v zero_set_finiteness_2 core_hyp_to_intermediate uncovered
  have primary := s.primary core_hyp_to_intermediate
  have analytic_approx_vanishing := s.analytic_approx_vanishing l taylor zero_set_finiteness_2 primary s.ideal_power_span_degree_bound_2
  have core_prop_5_premise := s.core_prop_5_premise l v h_main_implication_2 poly_sub_lift_rel analytic_approx_vanishing
  have analytic_approx_vanishing_2 := s.analytic_approx_vanishing_2 l e
  have analytic_approximation_vanishing := s.analytic_approximation_vanishing l e analytic_approx_vanishing_2
  have prop_interp_bound := s.prop_interp_bound l c taylor
  have star := s.star l e v analytic_approximation_vanishing prop_interp_bound
  have components := s.components l e v
  have deep := s.deep l e v core_prop_5_premise star components
  have core_prop_2_premise_chain_alt_2 := s.core_prop_2_premise_chain_alt_2 l e
  have main_theorem_assembly_valuation_transcendence_main := s.main_theorem_assembly_valuation_transcendence_main l c e v a core_prop_2_premise_chain_alt_2
  have between := s.between l c e v deep main_theorem_assembly_valuation_transcendence_main
  have prop_e_hypothesis_chain_2 := s.prop_e_hypothesis_chain_2 l e
  have main_theorem_statement_height_bound_conjectures_3_3 := s.main_theorem_statement_height_bound_conjectures_3_3 l e between prop_e_hypothesis_chain_2
  exact main_theorem_statement_height_bound_conjectures_3_3

end Core
end bounded_height_framework.height_bound_conjectures_2
