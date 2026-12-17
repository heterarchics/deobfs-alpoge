import Proofs.weierstrass_dimension_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

def structure_with_polynomial_data.limit_valuation {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) : ℝ :=
  sSup {b | ∀ᶠ L in random_matrix_product_filter n, (U.line_chart L).quotient_index φ = b}

def structure_with_polynomial_data.witt_vanishing_criterion {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (f : X → ℂ) (ξ : complex_vector_main_multivariable_approximation n) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.fiber_of_p ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def structure_with_polynomial_data.equiv_structure {X : Type} [TopologicalSpace X] {n : ℕ} (U V : structure_with_polynomial_data X n) (φ : X → ℝ) : Prop :=
  (∃ J, U.graded_automorphism V J) ∧ ∃ h ∈ V.cauchy_bounded_distance (φ - V.α), h ≠ 0

namespace valuation_dimension_and_covering_bounds

def dimension_bound_under_perturbation : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (χ : X → ℝ), U.valid_branch_chart → U.HasGoodLimit χ →
  ∃ c : ℕ, ∀ φ, U.HasGoodLimit φ → ∀ t ∈ Icc (-1 : ℝ) 1, dim (U.adjoin_element_reduction_mod_p (φ + t • χ)) ≤ dim (U.adjoin_element_reduction_mod_p (φ + (c : ℝ) • U.α)) ∧
    dim (U.cauchy_bounded_distance (φ + t • χ)) ≤ dim (U.cauchy_bounded_distance (φ + (c : ℝ) • U.α))

def dimension_bound_under_pullback : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : structure_with_polynomial_data X n)
  (π : X' → X) (d : ℕ) (φ β : X → ℝ) (h : X → ℂ) (k : ℕ), U.connected_branch_chart → U.degree_d_covering π d → U.HasGoodLimit φ → U.HasGoodLimit β →
  h ∈ U.cauchy_bounded_distance β → h ≠ 0 → dim (U.adjoin_element_reduction_mod_p φ) ≤ dim (U.adjoin_element_reduction_mod_p (φ + (k : ℝ) • β)) ∧
    dim ((U.pull π).adjoin_element_reduction_mod_p (φ ∘ π)) ≤ dim ((U.pull π).adjoin_element_reduction_mod_p ((φ + (k : ℝ) • β) ∘ π))

def multiplicity_characterization : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ) (c : ℝ), U.valid_branch_chart →
  U.HasGoodLimit φ → (∀ χ, U.HasGoodLimit χ → (∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.adjoin_element_reduction_mod_p (s • φ + χ))) →
    c ≤ U.atom_2 φ) ∧
  (c < U.atom_2 φ → ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop,
    c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.cauchy_bounded_distance ((k : ℝ) • (φ + ε • U.α))))

def multiplicity_properties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ), U.connected_branch_chart →
  U.HasGoodLimit φ → 0 ≤ U.atom_2 φ ∧ (∀ c > (0 : ℝ), U.atom_2 (c • φ) = c ^ (n + 1) * U.atom_2 φ) ∧
  Tendsto (fun ε : ℝ => U.atom_2 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.atom_2 φ)) ∧
  (∀ β, U.HasGoodLimit β → U.algebraic_independence_bounding β → ∀ t ≥ (0 : ℝ), U.atom_2 φ ≤ U.atom_2 (φ + t • β)) ∧ (∀ B, U.vertical_independent B → U.algebraic_independence_bounding B) ∧
  (U.Le 0 φ → U.algebraic_independence_bounding φ) ∧ (0 < U.atom_2 φ → ∀ ε > (0 : ℝ), U.algebraic_independence_bounding (φ + ε • U.α)) ∧
  (∀ c > (0 : ℝ), U.algebraic_independence_bounding φ → ∀ ε > (0 : ℝ), U.algebraic_independence_bounding (c • φ + ε • U.α)) ∧ ∃ c : ℕ, U.algebraic_independence_bounding ((c : ℝ) • U.α - φ)

def multiplicity_chart_invariance : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : structure_with_polynomial_data X (n + 1)) (J : X → ℂ) (φ : X → ℝ),
  U.connected_branch_chart → U.graded_automorphism V J → U.HasGoodLimit φ → V.atom_2 φ = U.atom_2 φ ∧ (V.algebraic_independence_bounding φ ↔ U.algebraic_independence_bounding φ)

def good_configuration_one_point_action_gl_transform : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V V' : structure_with_polynomial_data X n) (J J' : X → ℂ), U.connected_branch_chart →
  U.graded_automorphism V J → U.graded_automorphism V' J' → ∃ (T : structure_with_polynomial_data X n) (I I' : X → ℂ), T.p = U.p ∧ V.graded_automorphism T I ∧ V'.graded_automorphism T I'

def pullback_multiplicity_bound : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : structure_with_polynomial_data X (n + 1))
  (π : X' → X) (e : ℕ) (φ : X → ℝ), U.connected_branch_chart → U.degree_d_covering π e → U.HasGoodLimit φ → (U.pull π).atom_2 (φ ∘ π) ≤ e * U.atom_2 φ

def finite_difference_inequality : Prop := ∀ (n : ℕ) (R : ℕ → ℝ),
  (∀ a b : ℝ, (∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) →
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b))) ∧
  ∀ (h γ A : ℝ) (M : ℕ), (∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m) →
    (∀ m ∈ Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) →
      M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
        R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial

def weight_asymptotic_limit_existence : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)), U.valid_branch_chart →
  (∀ φ, U.HasGoodLimit φ → (∀ᶠ L in random_matrix_product_filter n, (U.line_chart L).quotient_index φ = U.limit_valuation φ) ∧ (∀ c : ℝ, U.limit_valuation (c • φ) = c * U.limit_valuation φ) ∧
    ∀ ψ, U.HasGoodLimit ψ → U.limit_valuation (φ + ψ) = U.limit_valuation φ + U.limit_valuation ψ) ∧ ∀ B, U.vertical_independent B → 0 ≤ U.limit_valuation B ∧
  Tendsto (fun m : ℕ => ((n + 1).factorial * dim (U.adjoin_element_reduction_mod_p (B + (m : ℝ) • U.α)) : ℝ) / m ^ (n + 1)) atTop (𝓝 U.max_fiber_cardinality) ∧
  Tendsto (fun m : ℕ => (n.factorial * (dim (U.adjoin_element_reduction_mod_p (B + (m : ℝ) • U.α)) - dim (U.adjoin_element_reduction_mod_p ((m : ℝ) • U.α))) : ℝ) / m ^ n)
    atTop (𝓝 (U.limit_valuation B))

def volume_derivative_inequality : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)), U.connected_branch_chart →
  0 < U.max_fiber_cardinality ∧ U.atom_2 U.α = U.max_fiber_cardinality ∧ ∀ B, U.vertical_independent B → ∀ t : ℝ, U.max_fiber_cardinality + t * ((n + 1) * U.limit_valuation B) ≤ U.atom_2 (U.α + t • B)

def scaled_volume_lower_bound_valuation_dimension_and_covering_bounds : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : structure_with_polynomial_data X (n + 1)) (φ B : X → ℝ) (s t : ℝ),
  U.connected_branch_chart → U.HasGoodLimit φ → U.vertical_independent B → 0 < s → U.equiv_structure V (s • φ) →
    V.max_fiber_cardinality / s ^ (n + 1) + t * ((n + 1) * V.limit_valuation B / s ^ n) ≤ U.atom_2 (φ + t • B)

def char_p_evaluation_identity : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (φ : X → ℝ), U.valid_branch_chart →
  U.HasGoodLimit φ → (∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.adjoin_element_reduction_mod_p φ) ∧ ∀ f ∈ U.adjoin_element_reduction_mod_p φ, ∀ x ∈ U.Ω,
    ‖f x‖ ^ 2 ≤ (U.top_val fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal * le_sq_bound W x) ∧
  ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.cauchy_bounded_distance φ) ∧ ∀ (f : X → ℂ) (C : ℝ), U.holomorphic_on_chart f →
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * le_sq_bound W x

def squarefree_value_density : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (φ : X → ℝ) (W : Fin r → X → ℂ),
  U.connected_branch_chart → U.HasGoodLimit φ → (∀ i, W i ∈ U.cauchy_bounded_distance φ) → W ≠ 0 → ∃ (V : structure_with_polynomial_data X n) (h : X → ℂ) (C : ℝ),
    U.equiv_structure V (φ + U.α) ∧ U.polynomial_growth_holomorphic h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      le_sq_bound W x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ≤ C * (‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)))

def multivariate_weight_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (φ : X → ℝ), U.valid_branch_chart →
  U.HasGoodLimit φ → ∃ E c : ℕ, ∀ s : ℝ, ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.cauchy_bounded_distance (s • φ + (c : ℝ) • U.α)) ∧
    ∀ k > (0 : ℝ), ∀ σ ∈ U.cauchy_bounded_distance (k • s • φ), ∃ C : ℝ, ∀ x ∈ U.Ω,
      ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) ≤ C * le_sq_bound W x

def volume_approximation_by_scaling : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ), U.connected_branch_chart →
  U.HasGoodLimit φ → 0 < U.atom_2 φ → ∀ ε > (0 : ℝ), ∃ (V : structure_with_polynomial_data X (n + 1)) (l : ℕ), 0 < l ∧
    U.equiv_structure V ((l : ℝ) • (φ + ε • U.α)) ∧ l ^ (n + 1) * U.atom_2 φ ≤ V.max_fiber_cardinality

def lipschitz_gradient_closure : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (v : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)),
  (∀ x, 0 ≤ v x) → Monotone v → (∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x))) →
  (∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t, v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) →
    LocallyLipschitz v ∧ ∀ x, 0 < v x → DifferentiableAt ℝ v x → (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D

def monotone_along_ray : Prop := ∀ (ι : Type) [Fintype ι] (v : (ι → ℝ) → ℝ) (β : ι → ℝ), LocallyLipschitz v → (∀ x, 0 ≤ v x) →
  (∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) → ∀ x, ∀ t ≥ (0 : ℝ), v x ≤ v (x + t • β)

def volume_monotonicity_lipschitz : Prop := ∀ (n : ℕ) (X ι : Type) [TopologicalSpace X] [Fintype ι] (U : structure_with_polynomial_data X (n + 1))
  (B : ι → X → ℝ), U.connected_branch_chart → (∀ i, U.HasGoodLimit (B i)) → LocallyLipschitz (fun x : ι → ℝ => U.atom_2 (∑ i, x i • B i)) ∧
    ∀ φ β, U.HasGoodLimit φ → U.HasGoodLimit β → (∀ V J, U.graded_automorphism V J → 0 ≤ V.limit_valuation β) → U.atom_2 φ ≤ U.atom_2 (φ + β)

def Dual : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (β : X → ℝ), U.connected_branch_chart →
  U.HasGoodLimit β → ((∀ t > (0 : ℝ), 0 < U.atom_2 (U.α + t • β)) ∨ ∀ V J, U.graded_automorphism V J → 0 ≤ V.limit_valuation β) →
    ∀ ε > (0 : ℝ), U.algebraic_independence_bounding (β + ε • U.α)

def analytic_function_algebra : Prop := ∀ (n k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : structure_with_polynomial_data X n)
  (π : X' → X) (W : Fin r → X → ℂ), U.valid_branch_chart → U.degree_d_covering π d → 0 < k → (∀ i, U.holomorphic_on_chart (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).degree_submodule ((U.pull π).integrand (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))

def submeanish_property : Prop := ∀ (n d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : structure_with_polynomial_data X (n + 1))
  (π : X' → X) (φ : X → ℝ), U.valid_branch_chart → U.degree_d_covering π d → U.HasGoodLimit φ →
    d * U.atom_2 (φ - (2 * n + 4 : ℝ) • U.α) ≤ (n + 1).factorial * dim ((U.pull π).adjoin_element_reduction_mod_p (φ ∘ π))

def interpolation_dimension_inequality : Prop := ∀ (n μ r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (Λ : X → ℝ)
  (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)), U.connected_branch_chart → U.HasGoodLimit Λ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.cauchy_bounded_distance ((k : ℝ) • Λ), (∀ x ∈ U.fiber_of_p (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.witt_vanishing_criterion σ (ξ j) (k * μ)) →
    r * U.max_fiber_cardinality * μ ^ (n + 1) ≤ U.atom_2 (Λ + (μ : ℝ) • U.α)

def separated_points_volume_bound : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (Λ : X → ℝ), U.connected_branch_chart →
  U.HasGoodLimit Λ → 0 < μ → ∃ (r : ℕ) (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)), Function.Injective ξ ∧
    (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) ∧ r * U.max_fiber_cardinality * μ ^ (n + 1) ≤ U.atom_2 (Λ + (μ : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.cauchy_bounded_distance ((k : ℝ) • Λ), (∀ i, U.witt_vanishing_criterion σ (ξ i) (k * μ)) → σ = 0

def interpolation_extension_bound : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)),
  U.connected_branch_chart → Function.Injective ξ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) → ∃ (V : structure_with_polynomial_data X (n + 1)) (χ : X → ℝ),
    U.graded_automorphism V 1 ∧ V.p = U.p ∧ V.is_difference_of_basis_elements χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.HasGoodLimit Λ → ∀ f ∈ V.cauchy_bounded_distance (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.cauchy_bounded_distance Λ, EqOn g f V.Ω ∧ ∀ i, U.witt_vanishing_criterion g (ξ i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.degree_d_covering π d → U.HasGoodLimit L →
      dim ((U.pull π).cauchy_bounded_distance (L ∘ π)) ≤
        dim ((V.pull π).cauchy_bounded_distance ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * U.max_fiber_cardinality * (μ + n).choose (n + 1))

def base_setup_properties : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (y : X → complex_vector_main_multivariable_approximation (d + 2)),
  U.valid_branch_chart → U.is_admissible_tuple y → U.vertical_independent (teichmuller_product y) ∧ U.is_difference_of_basis_elements (root_element y) ∧ U.Le 0 (root_element y) ∧
  (∀ V J, U.graded_automorphism V J → V.is_admissible_tuple y) ∧
  (∀ E : covering_space_data (d + 2), Continuous (E.proj y) ∧ U.degree_d_covering (E.proj y) E.deg) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.degree_d_covering π e → Continuous π → (U.pull π).is_admissible_tuple (y ∘ π) ∧
    ∀ E : covering_space_data (d + 2), admits_covering_lift y π → admits_covering_lift y (π ∘ E.proj (y ∘ π))

def complex_structure_derivation_valuation_complex : Prop := ∀ (n d μ : ℕ) (E : ℕ → covering_space_data (d + 2)) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1))
  (y : X → complex_vector_main_multivariable_approximation (d + 2)) (L : X → ℝ), degree_growth_condition E → U.connected_branch_chart → U.is_admissible_tuple y → U.is_difference_of_basis_elements L → 0 < μ → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).cauchy_bounded_distance (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.atom_2 (L - (1 / 2 : ℝ) • teichmuller_product y + (μ + 1 : ℝ) • U.α) + η)

def mth_root_existence {X : Type} [TopologicalSpace X] {n d : ℕ} (U : structure_with_polynomial_data X n) (y : X → complex_vector_main_multivariable_approximation d) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ r, U.polynomial_growth_holomorphic r ∧ ∀ x ∈ U.Ω, r x ^ m = y x i - y x j

def covering_map_topology : Prop := ∀ (n d m : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (y : X → complex_vector_main_multivariable_approximation (d + 2)),
  U.connected_branch_chart → IsOpen U.Ω → U.is_admissible_tuple y → 0 < m → ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e : ℕ), 0 < e ∧
    U.degree_d_covering π e ∧ Continuous π ∧ (U.pull π).connected_branch_chart ∧ admits_covering_lift y π ∧ mth_root_existence (U.pull π) (y ∘ π) m

def dim_bound_with_independence : Prop := ∀ (n d μ m : ℕ) (E : ℕ → covering_space_data (d + 2)) (X : Type) [TopologicalSpace X]
  (U : structure_with_polynomial_data X (n + 1)) (y : X → complex_vector_main_multivariable_approximation (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : X → ℝ), degree_growth_condition E → U.connected_branch_chart →
  U.is_admissible_tuple y → U.Indep (fun i x => y x (b i)) 1 → U.is_difference_of_basis_elements L → 0 < μ → 0 < m → mth_root_existence U y m → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).cauchy_bounded_distance (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.atom_2 (L - (1 / 2 - (μ + 1) / m : ℝ) • teichmuller_product y) + η)

def iterated_splitting : Prop := ∀ (n d m₀ : ℕ) (X ι : Type) [TopologicalSpace X] [Finite ι] (U : structure_with_polynomial_data X (n + 1))
  (y : X → complex_vector_main_multivariable_approximation (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : ι → X → ℝ), U.connected_branch_chart → IsOpen U.Ω → U.is_admissible_tuple y →
  U.Indep (fun i x => y x (b i)) 1 → (∀ i, U.is_difference_of_basis_elements (L i)) → ∀ η > (0 : ℝ),
    ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e m : ℕ), 0 < e ∧ m₀ < m ∧ U.degree_d_covering π e ∧ admits_covering_lift y π ∧
      mth_root_existence (U.pull π) (y ∘ π) m ∧ ∀ i, ((n + 1).factorial * dim ((U.pull π).cauchy_bounded_distance (L i ∘ π)) : ℝ) ≤
        e * (U.atom_2 (L i - (1 / 2 : ℝ) • teichmuller_product y) + η)

def kahler_differential_main : Prop := ∀ (n d m e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U V : structure_with_polynomial_data X (n + 1)) (J : X → ℂ) (y : X → complex_vector_main_multivariable_approximation (d + 2)) (κ : X → ℝ) (π : X' → X), U.connected_branch_chart → U.is_admissible_tuple y →
  U.is_difference_of_basis_elements κ → (∀ ε > (0 : ℝ), U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * root_element y x))) < ⊤) →
  U.graded_automorphism V J → U.degree_d_covering π e → 0 < m → mth_root_existence (U.pull π) (y ∘ π) m → ∀ᶠ L in random_matrix_product_filter n,
    e * (n * V.max_fiber_cardinality + (V.limit_valuation κ - 2 * V.limit_valuation (root_element y) / m)) ≤ 2 * ((V.pull π).line_chart L).defect_of_curve

def one_dim_setup {X : Type} [TopologicalSpace X] {n d : ℕ} (U : structure_with_polynomial_data X (n + 1)) (y : X → complex_vector_main_multivariable_approximation (d + 2)) (κ : X → ℝ) : Prop :=
  U.connected_branch_chart ∧ IsOpen U.Ω ∧ U.is_admissible_tuple y ∧ (∃ b : Fin (n + 1) → Fin (d + 2), U.Indep (fun i x => y x (b i)) 1) ∧
    U.weight_function_structure y κ

def Core : Prop := ∀ (n d M : ℕ) (X : Type) [TopologicalSpace X] (U V : structure_with_polynomial_data X (n + 1)) (y : X → complex_vector_main_multivariable_approximation (d + 2))
  (κ : X → ℝ) (v : ℤ × ℤ × ℤ), one_dim_setup U y κ → U.equiv_structure V (U.weighted_sum_of_generators y κ v) → ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → m * V.max_fiber_cardinality + (n * V.max_fiber_cardinality + (V.limit_valuation κ - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * V.max_fiber_cardinality - (2 * n + 4) * m ^ n * ((n + 1) * V.limit_valuation U.α) ≤ (n + 1).factorial * R m) ∧
    ∀ m ≤ M, (n + 1).factorial * R m ≤ U.atom_2 (κ + (m : ℝ) • U.weighted_sum_of_generators y κ v - (1 / 2 : ℝ) • teichmuller_product y) + η

def scaling_estimate : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (y : X → complex_vector_main_multivariable_approximation (d + 2))
  (κ : X → ℝ), one_dim_setup U y κ → ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (V' : structure_with_polynomial_data X (n + 1)) (l : ℕ), 0 < l →
    U.equiv_structure V' ((l : ℝ) • U.weighted_sum_of_generators y κ v) → ∃ V, U.equiv_structure V (U.weighted_sum_of_generators y κ (v + ((c : ℤ), 0, 0))) ∧
      V'.max_fiber_cardinality / l ^ (n + 1) + c * ((n + 1) * V'.limit_valuation U.α / l ^ n) ≤ V.max_fiber_cardinality

def finite_places_bijection : Prop := ∀ (n c : ℕ) (v : (Fin 3 → ℝ) → ℝ) (x k q : Fin 3 → ℝ) (A : ℝ), Continuous v → 0 < v x →
  DifferentiableAt ℝ v x → (∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) →
  (∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) → ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
    v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
    h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
    ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
      ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) →
  0 ≤ fderiv ℝ v x (k - (2 : ℝ) • q)

def box_twist_len_implies_dimension_bound_perturbation : Prop := entropy_admissibility → dimension_bound_under_perturbation

def box_twist_len_implies_dimension_bound_pullback : Prop := entropy_admissibility → dimension_bound_under_pullback

def implication_to_valuation_dimension_and_covering_bounds_2 : Prop := entropy_admissibility → dimension_bound_under_perturbation → multiplicity_characterization

def implication_to_valuation_dimension_and_covering_bounds_3 : Prop := entropy_admissibility → dimension_bound_under_perturbation → dimension_bound_under_pullback → multiplicity_characterization → multiplicity_properties

def implication_to_valuation_dimension_and_covering_bounds_4 : Prop := entropy_admissibility → dimension_bound_under_perturbation → dimension_bound_under_pullback → multiplicity_characterization → multiplicity_properties → multiplicity_chart_invariance

def box_twist_len_implies_extended_basis_chain : Prop := entropy_admissibility → good_configuration_one_point_action_gl_transform

def box_twist_len_implies_pullback_multiplicity_bound : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → multiplicity_characterization → multiplicity_properties → pullback_multiplicity_bound

def prop_c_weight_limit_implication : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → finite_difference_inequality → weight_asymptotic_limit_existence

def prop_d_volume_derivative_implication : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → dimension_bound_under_perturbation → multiplicity_characterization → weight_asymptotic_limit_existence → volume_derivative_inequality

def prop_e_scaled_volume_lower_bound_implication : Prop := entropy_admissibility → multiplicity_properties → multiplicity_chart_invariance → volume_derivative_inequality → scaled_volume_lower_bound_valuation_dimension_and_covering_bounds

def prop_f_wronskian_linear_map_implication : Prop := entropy_admissibility → char_p_evaluation_identity

def prop_g_weight_nonvanishing_extension_implication : Prop := entropy_admissibility → squarefree_value_density

def prop_h_multivariate_weight_bound_implication : Prop := entropy_admissibility → bump_function_estimate → char_p_evaluation_identity → multivariate_weight_bound

def prop_i_volume_approximation_by_scaling_implication : Prop := entropy_admissibility → dimension_bound_under_perturbation → multiplicity_characterization → multiplicity_properties → volume_derivative_inequality → squarefree_value_density → multivariate_weight_bound → volume_approximation_by_scaling

def prop_j_volume_monotonicity_lipschitz_implication : Prop := entropy_admissibility → multiplicity_properties → weight_asymptotic_limit_existence → scaled_volume_lower_bound_valuation_dimension_and_covering_bounds → volume_approximation_by_scaling → lipschitz_gradient_closure → monotone_along_ray → volume_monotonicity_lipschitz

def prop_implication_dual_chain : Prop := entropy_admissibility → multiplicity_properties → weight_asymptotic_limit_existence → volume_derivative_inequality → volume_monotonicity_lipschitz → Dual

def prop_pullback_linear_independence_chain : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → structure_embedding → analytic_function_algebra

def finite_place_valuation_bounds : Prop := entropy_admissibility → multiplicity_characterization → analytic_function_algebra → submeanish_property

def prop_n_analytic_approximation_and_vanishing : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → multiplicity_characterization → interpolation_dimension_inequality

def prop_o_transcendence_height_bounds_3 : Prop := entropy_admissibility → multiplicity_properties → interpolation_dimension_inequality → separated_points_volume_bound

def prop_interpolation_extension_bound_chain : Prop := entropy_admissibility → interpolation_extension_bound

def prop_base_setup_properties_chain : Prop := entropy_admissibility → base_setup_properties

def prop_star : Prop := entropy_admissibility → weight_asymptotic_limit_existence → Dual → separated_points_volume_bound → interpolation_extension_bound → base_setup_properties → complex_structure_derivation_valuation_complex

def prop_a_root_existence_implication : Prop := entropy_admissibility → base_setup_properties → covering_map_topology

def prop_c_dimension_bound_implication : Prop := entropy_admissibility → multiplicity_properties → multiplicity_chart_invariance → base_setup_properties → complex_structure_derivation_valuation_complex → dim_bound_with_independence

def prop_deep : Prop := entropy_admissibility → auxiliary_transfer_statement → multiplicity_properties → pullback_multiplicity_bound → volume_monotonicity_lipschitz → base_setup_properties → covering_map_topology → dim_bound_with_independence → iterated_splitting

def prop_d_hypothesis_chain : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → weight_asymptotic_limit_existence → base_setup_properties → kahler_differential_main

def main_theorem_implication_to_core : Prop := entropy_admissibility → full_structural_bundle_height_bound_conjectures_3 → good_configuration_one_point_action_gl_transform → dimension_bound_under_pullback → multiplicity_properties → multiplicity_chart_invariance → volume_derivative_inequality → submeanish_property → base_setup_properties
    → iterated_splitting → kahler_differential_main → Core

def prop_e_hypothesis_chain : Prop := entropy_admissibility → good_configuration_one_point_action_gl_transform → multiplicity_properties → multiplicity_chart_invariance → volume_derivative_inequality → scaled_volume_lower_bound_valuation_dimension_and_covering_bounds → char_p_evaluation_identity → squarefree_value_density →
    base_setup_properties → scaling_estimate

def order_prop_4_section_nonvanishing : Prop := finite_difference_inequality → finite_places_bijection

def tensor_evaluation_height_bounds : Prop := entropy_admissibility → multiplicity_properties → weight_asymptotic_limit_existence → volume_derivative_inequality → scaled_volume_lower_bound_valuation_dimension_and_covering_bounds → volume_approximation_by_scaling → monotone_along_ray → volume_monotonicity_lipschitz →
    Dual → base_setup_properties → Core → scaling_estimate → finite_places_bijection → perturbation_of_weight_function

structure conjunction_bundle_main_implication_framework : Prop where
  finite_diff_ineq : finite_difference_inequality
  rational_approx_set : lipschitz_gradient_closure
  monotone_along_ray_2 : monotone_along_ray
  bound_x_minus_y : box_twist_len_implies_dimension_bound_perturbation
  dim_bound_pullback : box_twist_len_implies_dimension_bound_pullback
  valuation_dim_covering_bounds : implication_to_valuation_dimension_and_covering_bounds_2
  valuation_dim_implication : implication_to_valuation_dimension_and_covering_bounds_3
  mult_chart_invariance : implication_to_valuation_dimension_and_covering_bounds_4
  common : box_twist_len_implies_extended_basis_chain
  pullback_multiplicity_2 : box_twist_len_implies_pullback_multiplicity_bound
  h_weight_limit : prop_c_weight_limit_implication
  chord_slope_val_bound : prop_d_volume_derivative_implication
  scaled_volume_lower_bound : prop_e_scaled_volume_lower_bound_implication
  evaluation : prop_f_wronskian_linear_map_implication
  orbit_eventually_not_proportional : prop_g_weight_nonvanishing_extension_implication
  fromSpecStalk_generic_is_dominant : prop_h_multivariate_weight_bound_implication
  volume_approx_scaling : prop_i_volume_approximation_by_scaling_implication
  volume_monotonicity_lipschitz_2 : prop_j_volume_monotonicity_lipschitz_implication
  dual : prop_implication_dual_chain
  diamond : prop_pullback_linear_independence_chain
  lowerBound : finite_place_valuation_bounds
  analytic_approx_vanishing_2 : prop_n_analytic_approximation_and_vanishing
  analytic_approximation_vanishing : prop_o_transcendence_height_bounds_3
  prop_interp_bound : prop_interpolation_extension_bound_chain
  base_setup_properties_2 : prop_base_setup_properties_chain
  star : prop_star
  exists_automorphism_scaling_root : prop_a_root_existence_implication
  dim_bound_implication : prop_c_dimension_bound_implication
  deep : prop_deep
  main_theorem_assembly_valuation_transcendence_main : prop_d_hypothesis_chain
  core : main_theorem_implication_to_core
  prop_e_hypothesis_chain_2 : prop_e_hypothesis_chain
  limit : order_prop_4_section_nonvanishing
  positivity : tensor_evaluation_height_bounds

theorem conjunction_bundle_main_implication_framework.top (s : conjunction_bundle_main_implication_framework) (l : entropy_admissibility) (c : full_structural_bundle_height_bound_conjectures_3) (x : structure_embedding) (p : bump_function_estimate) (w : auxiliary_transfer_statement) :
    perturbation_of_weight_function := by
  have bound_x_minus_y := s.bound_x_minus_y l
  have dim_bound_pullback := s.dim_bound_pullback l
  have valuation_dim_covering_bounds := s.valuation_dim_covering_bounds l bound_x_minus_y
  have valuation_dim_implication := s.valuation_dim_implication l bound_x_minus_y dim_bound_pullback valuation_dim_covering_bounds
  have mult_chart_invariance := s.mult_chart_invariance l bound_x_minus_y dim_bound_pullback valuation_dim_covering_bounds valuation_dim_implication
  have common := s.common l
  have pullback_multiplicity_2 := s.pullback_multiplicity_2 l c valuation_dim_covering_bounds valuation_dim_implication
  have h_weight_limit := s.h_weight_limit l c s.finite_diff_ineq
  have chord_slope_val_bound := s.chord_slope_val_bound l c bound_x_minus_y valuation_dim_covering_bounds h_weight_limit
  have scaled_volume_lower_bound := s.scaled_volume_lower_bound l valuation_dim_implication mult_chart_invariance chord_slope_val_bound
  have evaluation := s.evaluation l
  have orbit_eventually_not_proportional := s.orbit_eventually_not_proportional l
  have fromSpecStalk_generic_is_dominant := s.fromSpecStalk_generic_is_dominant l p evaluation
  have volume_approx_scaling := s.volume_approx_scaling l bound_x_minus_y valuation_dim_covering_bounds valuation_dim_implication chord_slope_val_bound orbit_eventually_not_proportional fromSpecStalk_generic_is_dominant
  have volume_monotonicity_lipschitz_2 := s.volume_monotonicity_lipschitz_2 l valuation_dim_implication h_weight_limit scaled_volume_lower_bound volume_approx_scaling s.rational_approx_set s.monotone_along_ray_2
  have dual := s.dual l valuation_dim_implication h_weight_limit chord_slope_val_bound volume_monotonicity_lipschitz_2
  have diamond := s.diamond l c x
  have lowerBound := s.lowerBound l valuation_dim_covering_bounds diamond
  have analytic_approx_vanishing_2 := s.analytic_approx_vanishing_2 l c valuation_dim_covering_bounds
  have analytic_approximation_vanishing := s.analytic_approximation_vanishing l valuation_dim_implication analytic_approx_vanishing_2
  have prop_interp_bound := s.prop_interp_bound l
  have base_setup_properties_2 := s.base_setup_properties_2 l
  have star := s.star l h_weight_limit dual analytic_approximation_vanishing prop_interp_bound base_setup_properties_2
  have exists_automorphism_scaling_root := s.exists_automorphism_scaling_root l base_setup_properties_2
  have dim_bound_implication := s.dim_bound_implication l valuation_dim_implication mult_chart_invariance base_setup_properties_2 star
  have deep := s.deep l w valuation_dim_implication pullback_multiplicity_2 volume_monotonicity_lipschitz_2 base_setup_properties_2 exists_automorphism_scaling_root dim_bound_implication
  have main_theorem_assembly_valuation_transcendence_main := s.main_theorem_assembly_valuation_transcendence_main l c h_weight_limit base_setup_properties_2
  have core := s.core l c common dim_bound_pullback valuation_dim_implication mult_chart_invariance chord_slope_val_bound lowerBound base_setup_properties_2 deep main_theorem_assembly_valuation_transcendence_main
  have prop_e_hypothesis_chain_2 := s.prop_e_hypothesis_chain_2 l common valuation_dim_implication mult_chart_invariance chord_slope_val_bound scaled_volume_lower_bound evaluation orbit_eventually_not_proportional base_setup_properties_2
  have limit := s.limit s.finite_diff_ineq
  have positivity := s.positivity l valuation_dim_implication h_weight_limit chord_slope_val_bound scaled_volume_lower_bound volume_approx_scaling s.monotone_along_ray_2 volume_monotonicity_lipschitz_2 dual
    base_setup_properties_2 core prop_e_hypothesis_chain_2 limit
  exact positivity

end valuation_dimension_and_covering_bounds
end bounded_height_framework.height_bound_conjectures_2
