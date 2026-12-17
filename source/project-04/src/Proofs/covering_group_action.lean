import Proofs.weight_function_modular_axioms
import Proofs.holomorphic_family_lifting

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

section h_section_25
variable {X Z T : Type} {n d : ℕ}

structure covering_group_action [TopologicalSpace X] [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X)
    (Ω : Set X) : Prop where
  covering : IsCoveringMapOn π Ω
  cont : ∀ g : G, Continuous fun z : Z => g • z
  inv : ∀ (g : G) z, π (g • z) = π z
  surj : ∀ x ∈ Ω, ∃ z, π z = x
  trans : ∀ z z', π z ∈ Ω → π z' = π z → ∃! g : G, g • z = z'

def separates_points_by_algebra_maps (S : Finset (Fin d)) (y : complex_vector_main_multivariable_approximation d) (φ : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, 0 < (Complex.exp (-φ * Complex.I) * (y j - y i)).re

def cocycle_periodicity_property [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] [MulAction G T] (π : Z → X) (c : T → T → ℝ)
    (σ : ℂ → X) (m : ℝ) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m

structure order_data_structure (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  E : Type
  [top : TopologicalSpace E]
  [act : MulAction G E]
  q : E → complex_vector_main_multivariable_approximation d
  principal : covering_group_action G q {y | Function.Injective y}
  N : ℕ → Subgroup G
  residual : residual_finiteness N
  F : ℕ → covering_space_data d
  r : ∀ j, E → (F j).E
  quotient : ∀ j, Continuous (r j) ∧ Function.Surjective (r j) ∧ (∀ e, (F j).q (r j e) = q e) ∧
    ∀ (g : G) e, r j (g • e) = r j e → g ∈ N j
  T : Type
  [universal_parametrization_main : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  w_bounded_cocycle : bounded_antisymmetric_cocycle c
  int_matrix_to_rat_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  fix : ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : E × ℝ → T,
    (∀ x : E × ℝ, Function.Injective (q x.1) → separates_points_by_algebra_maps S (q x.1) x.2 → ∀ᶠ x' in 𝓝 x, b x' = b x) ∧
    (∀ (g : G) e φ, b (g • e, φ) = g • b (e, φ)) ∧ ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1

attribute [instance] order_data_structure.grp order_data_structure.top order_data_structure.act order_data_structure.universal_parametrization_main

def fiber_norm_sum (π : Z → X) (s : Z → ℂ) (x : X) : ℝ := ∑' z : π ⁻¹' {x}, ‖s z‖ ^ 2

def nonvanishing_on_chart (U : structure_with_polynomial_data X n) (π : Z → X) (s : Z → ℂ) (ξ : complex_vector_main_multivariable_approximation n) : Prop := ∀ x ∈ U.fiber_of_p ξ, ∃ z, π z = x ∧ s z ≠ 0

def compact_nonvanishing_set (Δ : MvPolynomial (Fin n) ℂ) (K : Set (complex_vector_main_multivariable_approximation n)) : Prop := IsCompact K ∧ ∀ ξ ∈ K, MvPolynomial.eval ξ Δ ≠ 0

def frame_point_map (t : ℂ) : complex_vector_main_multivariable_approximation 1 := fun _ => t

def discriminant_zero_set (C : structure_with_polynomial_data X 1) : Set ℂ := {b | MvPolynomial.eval (frame_point_map b) C.Δ = 0}

variable [TopologicalSpace X] [TopologicalSpace Z]

def local_section_condition (C : structure_with_polynomial_data X 1) (O : Set ℂ) (τ : ℂ → X) : Prop :=
  IsOpen O ∧ ContinuousOn τ O ∧ ∀ t ∈ O, τ t ∈ C.Ω ∧ C.p (τ t) = frame_point_map t

def growth_bound_condition_order_weight_and_properties (U : structure_with_polynomial_data X n) (π : Z → X) (s : Z → ℂ) (L : X → ℝ) : Prop := (U.pull π).holomorphic_on_chart s ∧ ∃ C : ℝ, ∀ x ∈ U.Ω,
  ∀ A : Finset Z, (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C * Real.exp (L x)

def order_data_structure.equivariant_lift_condition (A : order_data_structure d) (y : X → complex_vector_main_multivariable_approximation d) [MulAction A.G Z] (π : Z → X) (ι : Z → A.E) : Prop :=
  covering_group_action A.G π univ ∧ Continuous ι ∧ (∀ (g : A.G) z, ι (g • z) = g • ι z) ∧ ∀ z, A.q (ι z) = y (π z)

structure one_dim_setup (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (L : X → ℝ) : Prop where
  lift_to_QD : C.valid_branch_chart
  principal : covering_group_action G π C.Ω
  w_bounded_cocycle : bounded_antisymmetric_cocycle c
  int_matrix_to_rat_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  direction_sum_bound : growth_bound_condition_order_weight_and_properties C π s L
  cont : ContinuousOn L C.Ω
  alive : ∀ ξ, nonvanishing_on_chart C π s ξ

structure potential_function_properties_order_weight_and_properties (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  sub : ∀ z b b', π z ∈ C.Ω → u z b' - u z b =
    ∑' g : G, (c (g • t₀) b' - c (g • t₀) b) * (‖s (g⁻¹ • z)‖ ^ 2 / fiber_norm_sum π s (π z))
  smooth : ∀ O τ b, local_section_condition (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => u (τ t) b) O

structure derivative_bound_structure (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X)
    (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  shift : ∀ z b b' m, π z ∈ C.Ω → (∀ t, c t b' = c t b + m) → u z b' = u z b + m
  leaf : ∀ O τ, local_section_condition (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => w (π (τ t))) O ∧
    ContDiffOn ℝ 1 (fun t => a (π (τ t))) O ∧ (∀ b, ContDiffOn ℝ 1 (fun t => u (τ t) b) O) ∧ ∀ t ∈ O,
      μ (π (τ t)) = complex_laplacian_of_log_norm_sq (fun t => w (π (τ t))) t ∧ 2 * Real.pi * |antisymmetric_derivative_pairing (fun t => a (π (τ t))) t| ≤ μ (π (τ t)) ∧
      ∀ b, ‖a (π (τ t)) + fderiv ℝ (fun t => u (τ t) b) t‖ ^ 2 ≤ μ (π (τ t))

end h_section_25

def main_existence_statement_order_weight_and_properties : Prop := ∀ (d : ℕ) (B : cohomological_data d),
  ∃ K : {y : complex_vector_main_multivariable_approximation d // Function.Injective y} → {y : complex_vector_main_multivariable_approximation d // Function.Injective y} → B.G, cone_ring_condition K ∧
    ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : {y : complex_vector_main_multivariable_approximation d // Function.Injective y} × ℝ → B.T,
      (∀ x, separates_points_by_algebra_maps S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧ ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))

def orderability_in_high_dim : Prop := ∀ d : ℕ, Nonempty (order_data_structure (d + 2))

def order_log_transform_property : Prop := ∀ (d : ℕ) (A : order_data_structure (d + 2)) (Y : ℂ → complex_vector_main_multivariable_approximation (d + 2)) (a : ℝ),
  (∀ i, MeromorphicAt (fun s => Y s i) 0) → (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) →
  log_growth_condition_height_bound_conjectures_3 Y (fun y => Real.log (squared_norm_sum_main_multivariable_approximation y)) a → cocycle_periodicity_property A.G A.q A.c Y (-a)

def order_continuous_injective_property_order_weight_and_properties_3 : Prop := ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (y : X → complex_vector_main_multivariable_approximation d), Continuous y →
  (∀ x, Function.Injective (y x)) → (∀ (E : covering_space_data d) (n : ℕ) (U : structure_with_polynomial_data X n), U.degree_d_covering (E.proj y) E.deg) ∧
  ∀ A : order_data_structure d, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction A.G Z) (π : Z → X) (ι : Z → A.E),
    A.equivariant_lift_condition y π ι

def order_local_trivialization_property_order_weight_and_properties_3 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : structure_with_polynomial_data X n) (π : Z → X), U.valid_branch_chart → covering_group_action G π U.Ω →
  (∀ O : Set (complex_vector_main_multivariable_approximation n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ τ : Fin U.max_fiber_cardinality → complex_vector_main_multivariable_approximation n → Z, (∀ i, (U.pull π).local_section O (τ i)) ∧
      ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.fiber_of_p ξ)) ∧
  (∀ O τ, (U.pull π).local_section O τ → U.local_section O (π ∘ τ) ∧ (∀ g : G, (U.pull π).local_section O fun ξ => g • τ ξ) ∧
    ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z) ∧
  (∀ z, π z ∈ U.Ω → ∃ O τ, (U.pull π).local_section O τ ∧ U.p (π z) ∈ O ∧ τ (U.p (π z)) = z) ∧
  (∀ O τ O' τ' ξ, (U.pull π).local_section O τ → (U.pull π).local_section O' τ' → ξ ∈ O → ξ ∈ O' → π (τ' ξ) = π (τ ξ) →
    ∃ g : G, ∀ᶠ ζ in 𝓝 ξ, τ' ζ = g • τ ζ)

def height_conjectures_and_cross_ratio : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (L : X → ℝ), U.connected_branch_chart →
  U.is_difference_of_basis_elements L → ∃ (K : Set (complex_vector_main_multivariable_approximation n)) (C : ℝ), compact_nonvanishing_set U.Δ K ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
    (e : ℕ) (b : ℝ), U.degree_d_covering π e → 0 ≤ b → ∀ f ∈ (U.pull π).cauchy_bounded_distance (L ∘ π),
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).fiber_of_p ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C * b * Real.exp (L x)

def order_discriminant_nonvanishing_property : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (K : Set (complex_vector_main_multivariable_approximation n)), compact_nonvanishing_set Δ K →
  ∃ (K' : Set (complex_vector_main_multivariable_approximation n)) (C : ℝ), compact_nonvanishing_set Δ K' ∧ ∀ (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n)
    (V : Submodule ℂ (X → ℂ)), U.valid_branch_chart → U.Δ = Δ → Module.Finite ℂ V → V ≠ ⊥ →
    (∀ f ∈ V, U.holomorphic_on_chart f ∧ ((∀ x ∈ U.Ω, U.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
      (∀ ξ ∈ K, ∑ᶠ x ∈ U.fiber_of_p ξ, ‖f x‖ ^ 2 ≤ 1) ∧
      ∃ x ∈ U.Ω, U.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C * U.max_fiber_cardinality * ‖f x‖ ^ 2

def finite_places_bijection : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : structure_with_polynomial_data X n) (π : Z → X) (L : X → ℝ) (K : Set (complex_vector_main_multivariable_approximation n)) (C c : ℝ) (s : ℕ → Z → ℂ), U.valid_branch_chart →
  covering_group_action G π U.Ω → ContinuousOn L U.Ω → compact_nonvanishing_set U.Δ K → 0 < c → (∀ j, (U.pull π).holomorphic_on_chart (s j)) →
  (∀ A : Finset G, ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ∑ g ∈ A, ‖s j ((k * g) • z)‖ ^ 2 ≤ C * Real.exp (L (π z))) →
  (∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) → ∃ f, growth_bound_condition_order_weight_and_properties U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def order_degree_growth_property : Prop := ∀ (n d : ℕ) (A : order_data_structure d) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (U : structure_with_polynomial_data X n) (y : X → complex_vector_main_multivariable_approximation d) (π : Z → X) (ι : Z → A.E) (L : X → ℝ) (c : ℝ), U.connected_branch_chart →
  Continuous y → (∀ x, Function.Injective (y x)) → A.equivariant_lift_condition y π ι → U.is_difference_of_basis_elements L → 0 < c →
  (∃ᶠ j in atTop, c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).cauchy_bounded_distance (L ∘ (A.F j).proj y))) →
    ∃ f, growth_bound_condition_order_weight_and_properties U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def good_hypothesis : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : structure_with_polynomial_data X n) (π : Z → X) (s : Z → ℂ), U.connected_branch_chart → covering_group_action G π U.Ω → (U.pull π).holomorphic_on_chart s →
  (∃ z, π z ∈ U.Ω ∧ s z ≠ 0) →
    ∃ O, IsOpen O ∧ O.Nonempty ∧ ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ nonvanishing_on_chart U π s ξ

def order_one_dim_cover_property : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : structure_with_polynomial_data X 1) (π : Z → X), C.valid_branch_chart → covering_group_action G π C.Ω →
  (∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (frame_point_map t) C.Δ) ∧ (discriminant_zero_set C).Finite ∧
  (∀ O : Set ℂ, IsOpen O → Convex ℝ O → O ⊆ (discriminant_zero_set C)ᶜ → ∃ τ : Fin C.max_fiber_cardinality → ℂ → Z, (∀ i, local_section_condition (C.pull π) O (τ i)) ∧
    ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.fiber_of_p (frame_point_map t))) ∧
  (∀ z, π z ∈ C.Ω → ∃ O τ, local_section_condition (C.pull π) O τ ∧ C.p (π z) 0 ∈ O ∧ τ (C.p (π z) 0) = z) ∧
  ∀ O τ, local_section_condition (C.pull π) O τ → (∀ g : G, local_section_condition (C.pull π) O fun t => g • τ t) ∧
    (∀ t ∈ O, (∀ᶠ z in 𝓝[π ⁻¹' C.Ω] (τ t), τ (C.p (π z) 0) = z) ∧ ∀ᶠ x in 𝓝[C.Ω] (π (τ t)), π (τ (C.p x 0)) = x) ∧
    (∀ O' τ' t, local_section_condition (C.pull π) O' τ' → t ∈ O → t ∈ O' → π (τ' t) = π (τ t) → ∃ g : G, ∀ᶠ w in 𝓝 t, τ' w = g • τ w) ∧
    ∀ s L, growth_bound_condition_order_weight_and_properties C π s L → ContinuousOn L C.Ω → cone_fibration_structure O (fun (g : G) t => s (g⁻¹ • τ t)) ∧
      ∀ t ∈ O, fiber_norm_sum π s (π (τ t)) = sum_of_squared_norms (fun (g : G) t => s (g⁻¹ • τ t)) t

def order_finite_vanishing_property : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : structure_with_polynomial_data X 1) (π : Z → X) (s : Z → ℂ) (L : X → ℝ), C.valid_branch_chart → covering_group_action G π C.Ω → C.HasGoodLimit L →
  growth_bound_condition_order_weight_and_properties C π s L → (∃ t ∉ discriminant_zero_set C, nonvanishing_on_chart C π s (frame_point_map t)) → {t | ¬nonvanishing_on_chart C π s (frame_point_map t)}.Finite

def nonzero_element_with_property : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (B : Set ℂ), C.valid_branch_chart → B.Finite →
  ∃ Δ, structure_with_polynomial_data.valid_branch_chart ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ ∧
    (∀ f, C.polynomial_growth_holomorphic f → structure_with_polynomial_data.polynomial_growth_holomorphic ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ f) ∧ ∀ φ, C.HasGoodLimit φ →
      structure_with_polynomial_data.HasGoodLimit ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ ∧ structure_with_polynomial_data.quotient_index ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ = C.quotient_index φ

def subadditive_monotone_functional : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T), one_dim_setup G C π c s L →
    ∃ u, potential_function_properties_order_weight_and_properties G C π c s t₀ u

def order_log_measure_existence_property : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T) (u : Z → T → ℝ),
  one_dim_setup G C π c s L → potential_function_properties_order_weight_and_properties G C π c s t₀ u → ∃ μ a, derivative_bound_structure G C π c (fun x => Real.log (fiber_norm_sum π s x)) μ a u

def order_smooth_measure_bound_property : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ),
  C.valid_branch_chart → covering_group_action G π C.Ω → derivative_bound_structure G C π c w μ a u →
    ContinuousOn a C.Ω ∧ ContinuousOn μ C.Ω ∧ (∀ x ∈ C.Ω, 0 ≤ μ x) ∧
    ContDiffOn ℝ 2 (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), w x) (discriminant_zero_set C)ᶜ ∧
    ContDiffOn ℝ 1 (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), a x) (discriminant_zero_set C)ᶜ ∧ ∀ t ∉ discriminant_zero_set C,
      complex_laplacian_of_log_norm_sq (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), w x) t = ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), μ x ∧
      2 * Real.pi * |antisymmetric_derivative_pairing (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), a x) t| ≤ ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), μ x

def order_path_integral_bound_property : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.valid_branch_chart → covering_group_action G π C.Ω → derivative_bound_structure G C π c w μ a u → 0 < l →
  ContinuousOn x (Icc 0 l) → ContDiff ℝ 1 η → (∀ θ ∈ Icc 0 l, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → x l = x 0 →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def order_circle_integral_formula_property : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ r : ℝ) (Φ : X → ℂ → ℝ) (b : Option ℂ), C.chart_parametrization_condition β e σ r₀ → 0 < r → r < r₀ →
  (∀ c, b = some c → c ∈ discriminant_zero_set C) → ContinuousOn (Function.uncurry Φ) (C.Ω ×ˢ univ) →
  (∀ x v (l : ℝ), 0 ≤ l → Φ x (l • v) = l * Φ x v) →
    circle_integral_of_form (fun t v => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), Φ x v) b r = ∑ i with β i = b, ∫ θ in (0 : ℝ)..2 * Real.pi,
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) (deriv (fun θ => branch_map b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) θ)

def spectral_gap_estimate : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.valid_branch_chart → covering_group_action G π C.Ω → derivative_bound_structure G C π c w μ a u → C.chart_parametrization_condition β e σ r₀ →
  (∀ i, cocycle_periodicity_property G π c (σ i) (m i)) → (∀ c, b = some c → c ∈ discriminant_zero_set C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |circle_integral_of_form (fun t => ⇑(∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.max_fiber_cardinality * circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), w x) t) * ‖v‖) b r

def spectral_sum_bound_order_weight_and_properties : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : structure_with_polynomial_data X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), one_dim_setup G C π c s L →
  C.log_asymptotic_bound L δ → C.chart_parametrization_condition β e σ r₀ → (∀ i, cocycle_periodicity_property G π c (σ i) (m i)) → |∑ i, m i| ≤ 2 * δ

def height_ratio_bound_order_weight_and_properties : Prop := ∀ (d : ℕ) (A : order_data_structure (d + 2)) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (C : structure_with_polynomial_data X 1) (y : X → complex_vector_main_multivariable_approximation (d + 2)) (π : Z → X) (ι : Z → A.E) (s : Z → ℂ) (L : X → ℝ),
  C.valid_branch_chart → C.is_admissible_tuple y → A.equivariant_lift_condition y π ι → C.HasGoodLimit L → growth_bound_condition_order_weight_and_properties C π s L → (∃ t ∉ discriminant_zero_set C, nonvanishing_on_chart C π s (frame_point_map t)) →
    C.quotient_index (teichmuller_product y) ≤ 2 * C.quotient_index L

def field_extension_property_order_weight_and_properties : Prop := ∀ (d : ℕ) (A : order_data_structure (d + 2)), degree_growth_condition A.F

end bounded_height_framework.height_bound_conjectures_2.Order
