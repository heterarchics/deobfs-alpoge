import Proofs.weight_function_modular_axioms

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation cauchy_integral_torus)

variable {X : Type} {n d : ℕ}

def product_ball (h_q : lifting_data_valuation_ring_axioms n) (ρ : Fin n → ℝ) : Set (lifting_data_valuation_ring_axioms n) := {ζ | ∀ i, ‖ζ i - h_q i‖ < ρ i}

def grid_point {R : Type} [CommMonoid R] (a : Fin n → ℕ) (z : Fin n → R) : R := ∏ i with 0 < a i, z i

def distance_p1X_2L {R : Type} [CommRing R] (y : Fin d → R) : R := ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)

structure local_data_structure_discriminant_height_main (X : Type) (n : ℕ) where
  V : structure_with_polynomial_data X n
  J : X → ℂ
  c : lifting_data_valuation_ring_axioms n
  r : ℝ
  ι : lifting_data_valuation_ring_axioms n → X

namespace local_data_structure_discriminant_height_main
variable (T : local_data_structure_discriminant_height_main X n)

def image_subring : Set (lifting_data_valuation_ring_axioms n) := {ζ ∈ ball T.c (2 * T.r) | MvPolynomial.eval ζ T.V.Δ ≠ 0}

def filtration_isomorphic (φ : X → ℝ) (l : lifting_data_valuation_ring_axioms n → ℂ) : Prop :=
  ∃ C, ∀ ζ ∈ T.image_subring, l ζ ≠ 0 ∧ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| ≤ C

def has_log_norm_bound (φ : X → ℝ) : Prop := ∃ l, DifferentiableOn ℂ l T.image_subring ∧ T.filtration_isomorphic φ l

def monomial_dominates_vector (y : X → lifting_data_valuation_ring_axioms d) (a : Fin n → ℕ) : Prop := ∃ (l : Fin d) (Y : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms d) (C : ℝ),
  ContinuousOn Y (ball T.c (2 * T.r)) ∧ (∀ ζ ∈ T.image_subring, y (T.ι ζ) = y (T.ι ζ) l • Y ζ) ∧ ∀ ζ ∈ ball T.c (2 * T.r),
    ‖Y ζ‖ ≤ C ∧ ‖∏ i, ζ i ^ a i‖ ≤ C * ‖distance_p1X_2L (Y ζ)‖ ∧ ‖distance_p1X_2L (Y ζ)‖ ≤ C * ‖∏ i, ζ i ^ a i‖

def is_valid_path [TopologicalSpace X] (U : structure_with_polynomial_data X n) : Prop := U.graded_automorphism T.V T.J ∧ 0 < T.r ∧ T.V.local_section T.image_subring T.ι

end local_data_structure_discriminant_height_main

variable [TopologicalSpace X]

def ratio_set_condition {N : ℕ} (U : structure_with_polynomial_data X n) (T : Fin N → local_data_structure_discriminant_height_main X n) : Prop := (∀ γ, (T γ).is_valid_path U) ∧
  ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → ∃ γ, (T γ).V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p x) = x

structure atlas_condition {N : ℕ} (U : structure_with_polynomial_data X n) (y : X → lifting_data_valuation_ring_axioms d) (κ : X → ℝ) (T : Fin N → local_data_structure_discriminant_height_main X n) (σ : Fin N → X → ℂ)
    (a : Fin N → Fin n → ℕ) (c : ℕ) : Prop where
  covers : ratio_set_condition U T
  free : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (κ + (c : ℝ) • U.α)
  V_smoothness_transfer : ∀ γ, U.monodromy_around_circle (σ γ)
  local_equation_def : ∀ γ, (T γ).filtration_isomorphic U.α (σ γ ∘ (T γ).ι)
  monomial : ∀ γ, (T γ).monomial_dominates_vector y (a γ)
  canonical : ∀ γ, (T γ).filtration_isomorphic κ fun ζ => (T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ
  norm_bound_term : ∀ γ, ∃ C, ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + squared_norm_sum_main_multivariable_approximation ((T γ).V.p x)) ≤ C * Real.exp (c * U.α x)
  jacobian : ∀ γ γ', ∃ C, ∀ ζ ∈ (T γ').image_subring, ∀ x ∈ (T γ).V.Ω, x = (T γ').ι ζ →
    ‖σ γ x‖ ^ (2 * c) * ‖(T γ').J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖(T γ).J x‖ ^ 2

def nonvanishing_poly_dense : Prop := ∀ (n : ℕ) (O : Set (lifting_data_valuation_ring_axioms n)) (Δ : MvPolynomial (Fin n) ℂ), IsOpen O → Δ ≠ 0 →
  O ⊆ closure {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} ∧ volume {ζ : lifting_data_valuation_ring_axioms n | MvPolynomial.eval ζ Δ = 0} = 0 ∧
    (Convex ℝ O → IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0})

def mean_value_inequality_discriminant_height_main : Prop := ∀ (n : ℕ) (h_q : lifting_data_valuation_ring_axioms n) (ρ : Fin n → ℝ) (Δ : MvPolynomial (Fin n) ℂ) (F : lifting_data_valuation_ring_axioms n → ℂ),
  (∀ i, 0 < ρ i) → MvPolynomial.eval h_q Δ ≠ 0 → DifferentiableOn ℂ F {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ Δ ≠ 0} →
    ENNReal.ofReal (‖F h_q‖ ^ 2 * ∏ i, ρ i ^ 2) ≤ ∫⁻ ζ in {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2

def pullback_covering_property : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (V : Fin N → structure_with_polynomial_data X n)
  (J : Fin N → X → ℂ), U.connected_branch_chart → (∀ γ, U.graded_automorphism (V γ) (J γ)) →
  volume (U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (V γ).Ω}) = 0 ∧ (∀ γ, ∀ x ∈ (V γ).Ω, (V γ).Ω ∈ 𝓝[U.Ω] x) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.degree_d_covering π e →
      π ⁻¹' U.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω})

def section_lifting_property : Prop := ∀ (n d e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (V : structure_with_polynomial_data X n)
  (y : X → lifting_data_valuation_ring_axioms d) (π : X' → X) (O : Set (lifting_data_valuation_ring_axioms n)) (ι : lifting_data_valuation_ring_axioms n → X) (Y : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms d) (h_q : lifting_data_valuation_ring_axioms n) (z₀ : X'),
  V.degree_d_covering π e → admits_covering_lift y π → IsOpen O → Convex ℝ O → V.local_section {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} ι →
  ContinuousOn Y O → (∀ ζ ∈ O, Function.Injective (Y ζ) ∧ (MvPolynomial.eval ζ V.Δ ≠ 0 → Y ζ = y (ι ζ))) →
  h_q ∈ O → MvPolynomial.eval h_q V.Δ ≠ 0 → π z₀ = ι h_q →
    ∃ τ, (V.pull π).local_section {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} τ ∧ τ h_q = z₀ ∧
      ∀ ζ ∈ O, MvPolynomial.eval ζ V.Δ ≠ 0 → π (τ ζ) = ι ζ

def main_pointwise_bound_discriminant_height_main_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (T : local_data_structure_discriminant_height_main X n) (φ : X → ℝ),
  U.connected_branch_chart → T.is_valid_path U → ContinuousOn φ U.Ω → T.has_log_norm_bound φ → ∃ C ≥ (0 : ℝ), ∀ (X' : Type) [TopologicalSpace X']
    (π : X' → X) (e : ℕ) (f : X' → ℂ) (M : ℝ≥0) (h_q : lifting_data_valuation_ring_axioms n) (ρ : Fin n → ℝ) (τ : lifting_data_valuation_ring_axioms n → X'), U.degree_d_covering π e →
    (U.pull π).monodromy_around_circle f → (U.pull π).top_val (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (π z)))) ≤ M →
    (∀ i, 0 < ρ i) → h_q ∈ T.image_subring → product_ball h_q ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).local_section (product_ball h_q ρ ∩ T.image_subring) τ →
    (∀ ζ ∈ product_ball h_q ρ ∩ T.image_subring, π (τ ζ) = T.ι ζ) →
      ‖f (τ h_q)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_q)) * ‖T.J (T.ι h_q)‖ ^ 2

def induction_scheme_discriminant_height_main (P : ∀ {n d N : ℕ} {X : Type} [TopologicalSpace X], structure_with_polynomial_data X n → (X → lifting_data_valuation_ring_axioms (d + 2)) → (X → ℝ) →
    (Fin N → local_data_structure_discriminant_height_main X n) → ℕ → Prop) : Prop :=
  ∀ (n d N c : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (y : X → lifting_data_valuation_ring_axioms (d + 2)) (κ : X → ℝ)
    (T : Fin N → local_data_structure_discriminant_height_main X n) (σ : Fin N → X → ℂ) (a : Fin N → Fin n → ℕ), U.connected_branch_chart → U.is_admissible_tuple y →
      atlas_condition U y κ T σ a c → P U y κ T c

def construction_property : Prop := induction_scheme_discriminant_height_main fun U y κ T _ => ∀ v,
  U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.bounded_hull y κ v) ∧ ContinuousOn (U.bounded_hull y κ v) U.Ω ∧ ∀ γ, (T γ).has_log_norm_bound (U.bounded_hull y κ v)

def integral_finiteness_from_charts : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (T : Fin N → local_data_structure_discriminant_height_main X n) (G : X → ℝ),
  U.connected_branch_chart → ratio_set_condition U T → ContinuousOn G U.Ω →
  (∀ γ, ∫⁻ ζ in (T γ).image_subring, ENNReal.ofReal (G ((T γ).ι ζ) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2) < ⊤) →
    U.top_val (fun x => ENNReal.ofReal (G x)) < ⊤

def monomial_integral_finite : Prop := ∀ (n : ℕ) (a : Fin n → ℕ) (c : lifting_data_valuation_ring_axioms n) (R : ℝ), ∀ ε > (0 : ℝ),
  ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖grid_point a ζ‖ ^ 2) < ⊤

def eventual_valuation_bound : Prop := induction_scheme_discriminant_height_main fun U y κ _ _ =>
  ∀ ε > (0 : ℝ), U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * root_element y x))) < ⊤

def sublevel_set_inclusion : Prop := induction_scheme_discriminant_height_main fun {_ _ _ X} _ U y κ _ _ => ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X']
  (π : X' → X) (e : ℕ), U.degree_d_covering π e → admits_covering_lift y π →
    (U.pull π).submatrix_adjugate_row (U.bounded_hull y κ v ∘ π) ⊆ (U.pull π).bounded_function_subalgebra ((κ + U.bounded_hull y κ v) ∘ π)

def extension_with_exp_bound : Prop := induction_scheme_discriminant_height_main fun {n _ _ X} _ U y κ T c => ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (s : Fin r → X → ℂ), 0 < k →
  (∀ i, s i ∈ U.bounded_function_subalgebra ((k : ℝ) • U.bounded_hull y κ v)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.monodromy_around_circle f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.bounded_hull y κ v x + (c * (n + 2) : ℕ) * U.α x)) ∧
      max_abs_value s x₀ ^ (k : ℝ)⁻¹ * Real.exp ((c * (n + 2) : ℕ) * U.α x₀) ≤ ‖f x₀‖ ^ 2

def closure_limit_property : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (φ G : X → ℝ) (A : Set X) (C : ℝ),
  U.valid_branch_chart → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → ContinuousOn G U.Ω → A ⊆ U.Ω →
  (∀ x₀ ∈ A, ∃ f, U.monodromy_around_circle f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2) →
    ∀ x₀ ∈ U.Ω ∩ closure A, ∃ f, U.monodromy_around_circle f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2

def height_approximation_main : Prop := induction_scheme_discriminant_height_main fun U y κ _ _ => U.weight_function_structure y κ

def mean_value_theorem_bundle : Prop := cauchy_integral_torus → covering_analytic_extension → nonvanishing_poly_dense → mean_value_inequality_discriminant_height_main
def common_zeros_implies_opaque : Prop := entropy_admissibility → pullback_covering_property
def connected_implies_opaque : Prop := nonvanishing_poly_dense → section_lifting_property
def bound_implies_opaque_discriminant_height_main_2 : Prop := entropy_admissibility → mean_value_inequality_discriminant_height_main → main_pointwise_bound_discriminant_height_main_2
def combining_implies_opaque : Prop := entropy_admissibility → construction_property
def covering_implies_opaque : Prop := entropy_admissibility → pullback_covering_property → integral_finiteness_from_charts
def finite_generation_bundle : Prop := entropy_admissibility → construction_property → integral_finiteness_from_charts → monomial_integral_finite → eventual_valuation_bound
def pullback_weight_bundle : Prop := entropy_admissibility → pullback_covering_property → section_lifting_property → main_pointwise_bound_discriminant_height_main_2 → construction_property → sublevel_set_inclusion
def extension_exp_bound_bundle : Prop := entropy_admissibility → bump_function_estimate → pullback_covering_property → main_pointwise_bound_discriminant_height_main_2 → construction_property → extension_with_exp_bound
def closure_limit_bundle_implies_extension : Prop := entropy_admissibility → closure_limit_property
def main_theorem_hypotheses_implies_weight_bound : Prop := entropy_admissibility → pullback_covering_property → construction_property → eventual_valuation_bound → sublevel_set_inclusion → extension_with_exp_bound → closure_limit_property → height_approximation_main

theorem main_theorem_weight_bounded_below (V_smoothness_transfer : cauchy_integral_torus) (connected : nonvanishing_poly_dense) (mean : mean_value_theorem_bundle) (common : common_zeros_implies_opaque)
    (lift : connected_implies_opaque) (bound : bound_implies_opaque_discriminant_height_main_2) (comb : combining_implies_opaque) (cover : covering_implies_opaque)
    (integral : monomial_integral_finite) (finite : finite_generation_bundle) (norm_bound_term : pullback_weight_bundle) (h_limit_var : extension_exp_bound_bundle) (limit : closure_limit_bundle_implies_extension)
    (canonical : main_theorem_hypotheses_implies_weight_bound) (f_is_additive : entropy_admissibility) (point : bump_function_estimate) : height_approximation_main :=
  have hc := common f_is_additive
  have hb := bound f_is_additive (mean V_smoothness_transfer f_is_additive.covering_analytic_ext connected)
  canonical f_is_additive hc (comb f_is_additive) (finite f_is_additive (comb f_is_additive) (cover f_is_additive hc) integral)
    (norm_bound_term f_is_additive hc (lift connected) hb (comb f_is_additive)) (h_limit_var f_is_additive point hc hb (comb f_is_additive)) (limit f_is_additive)

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
