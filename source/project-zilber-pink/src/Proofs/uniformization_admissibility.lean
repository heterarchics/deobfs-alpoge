import Mathlib
import Proofs.lifted_set_symplectic
import Proofs.theta_series_transcendence
import Proofs.analytic_section_surjectivity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def is_admissible_parametrization (U : proper_analytic_action_data G m) (β : ℂ → upper_triangle_function G) : Prop := AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical ∧ Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def chain_and_tails_property (U : proper_analytic_action_data G m) (φ : upper_triangle_function G → ℂ) : Prop := ∀ β, is_admissible_parametrization U β → has_exponential_bound fun u => φ (β u)
def ideal_is_prime_zero_locus (U : proper_analytic_action_data G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def good_element_structure_valuation_integral_closure_convergence (U : proper_analytic_action_data G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = extend_action γ v
structure is_good_uniformization (U : proper_analytic_action_data (g + r) m) : Prop where
  h_fixes_low_vectors : ∀ γ ∈ U.Γ, fixes_low_vectors γ ∧ (approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) 1 ∨ approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ extended_siegel_domain g r
  grow_function : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(at_5 (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : good_element_structure_valuation_integral_closure_convergence U
  conn : IsPreconnected U.Ω
structure normalization_structure (U : proper_analytic_action_data G m) {v1 : upper_triangle_function G} (C : analytic_connection_data U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.tower_fixed_subgroup (extend_action γ v) = ε • (coord_is_special ℂ γ * C.tower_fixed_subgroup v)
  to_witness : ∀ i j, chain_and_tails_property U fun v => C.tower_fixed_subgroup v i j
  restrict_upper : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def evaluation_structure_derivation_wronskian_galois_invariance (g r : ℕ) : Set (upper_triangle_function (g + r)) := {v | sym v ∈ extended_siegel_domain g r}
def is_bounded_by_X (v : upper_triangle_function (g + r)) (X : ℝ) : Prop := matrix_quadratic_form_bounds.good_uniformization_hypotheses.spectral_gap_data (restrict_upper (delta_i (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(at_5 (sym v) i j).im| ≤ X
def is_polynomially_bounded_analytic (F : upper_triangle_function (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (evaluation_structure_derivation_wronskian_galois_invariance g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, ∀ X : ℝ, 1 ≤ X → is_bounded_by_X v X → ‖F v‖ ≤ C * X ^ n
def nonvanishing_product_set {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def dx_ratio_eq_co_ratio {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.proportional_entries_from θ c₀ T)
def growth_param_conditions {M : ℕ} (𝒯 : Finset (Finset (separating_model_data g M))) (𝒰 : Finset (coefficient_sum_type g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def is_standard_chart {M : ℕ} (U : proper_analytic_action_data (g + r) (Option (coefficient_sum_type g r M))) (c₀ : coefficient_sum_type g r M) (𝒰 : Finset (coefficient_sum_type g r M)) : Prop :=
  U.Γ = star_preserves_lie_bracket g r M ∧ U.Ω = sym ⁻¹' nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰 ∧ U.x = fun v => dx_ratio_eq_co_ratio (co M) c₀ 𝒰 (sym v)
structure chart_data_structure (g r M L : ℕ) (c₀ : coefficient_sum_type g r M) where
  n : ℕ
  U : proper_analytic_action_data (g + r) (Fin n)
  v1 : upper_triangle_function (g + r)
  C : analytic_connection_data U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : coefficient_sum_type g r M → Fin n
  mu : is_good_uniformization U
  full : normalization_structure U C
  zero_set_periodic_point_existence : ideal_is_prime_zero_locus U P
  indicator_nnreal_module_map_teichmuller : U.Γ = star_preserves_lie_bracket g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.proportional_entries_from (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def lift_decomposition_property : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data G m) (Q : bezout_coprime_data d (m ⊕ e))
  (S : Set (full_point G d e)) β, (∀ p ∈ S, sub_equiv_inductive U Q p.1 p.2) → Lift Q.h S β →
    is_admissible_parametrization U (fun u => (β u).2.1) ∧ ∀ j, has_exponential_bound fun u => (β u).2.2 j
def nonzero_set_preconnected : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def prime_ideal_zero_locus_existence : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.theta_specialization θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ nonvanishing_product_set X θ 𝒰 ∧ MvPolynomial.eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, valid_params_probabilistic_independence_bounds (θ T) x) →
    ∀ W, F.is_irreducible_component_irreducible_component_dimension_3 X (F.theta_specialization θ) W → (W ∩ nonvanishing_product_set X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ dx_ratio_eq_co_ratio θ c₀ 𝒰 '' nonvanishing_product_set X θ 𝒰 ∧
      ∀ T ∈ nonvanishing_product_set X θ 𝒰, (dx_ratio_eq_co_ratio θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def reduced_equiv_property : Prop := ∀ g r : ℕ, IsOpen (evaluation_structure_derivation_wronskian_galois_invariance g r) ∧ Convex ℝ (evaluation_structure_derivation_wronskian_galois_invariance g r) ∧ ∃ 𝓗 : Subalgebra ℂ (upper_triangle_function (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ is_polynomially_bounded_analytic F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : upper_triangle_function g → ℂ, modular_growth_bound F → (fun v => F (restrict_upper (delta_i (sym v)))) ∈ 𝓗
def subalgebra_from_hypotheses : Prop := strip_domain_existence → theta_series_lie_algebra.germ_valuation_axioms → reduced_equiv_property
def injective_fderiv_and_chart_existence : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → (∀ c₀, ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, co M (sym v) c₀ ≠ 0 → ∃ f : finset_inr_univ (g + r) → coefficient_sum_type g r M,
    Function.Injective (fderiv ℂ (fun y p => F.proportional_entries_from (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, growth_param_conditions 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : proper_analytic_action_data (g + r) (Option (coefficient_sum_type g r M)), is_standard_chart U c₀ 𝒰 ∧ is_good_uniformization U ∧ (U.Ω.Nonempty → ∃ P, ideal_is_prime_zero_locus U P)
def main_conjunction_of_hypotheses_good_uniformization_hypotheses : Prop := symplectic_action_axiom → symplectic_embedding_axioms → orbit_decomposition_axioms → complex_conjugation_axioms → orbit_stabilizer_axioms → group_action_analytic_cocycle → measurable_bounded_measurable_bounded_integrability → prop_canonical_bound → nonzero_set_preconnected → prime_ideal_zero_locus_existence → reduced_equiv_property → injective_fderiv_and_chart_existence
def norm_polynomial_growth_bound : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ transcendence_flatness_framework g, ∀ X : ℝ, 1 ≤ X → matrix_quadratic_form_bounds.good_uniformization_hypotheses.spectral_gap_data v X →
  ‖rational_theta_series M (sym v)‖⁻¹ ≤ C * X ^ n
def growth_bound_from_hypotheses_good_uniformization_hypotheses : Prop := matrix_quadratic_form_bounds.differential_order → s_unit_equation_bound → group_action_analytic_cocycle → norm_polynomial_growth_bound
def exponential_growth_bound_good_uniformization_hypotheses : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data (g + r) m), is_good_uniformization U → ∀ β, is_admissible_parametrization U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → is_bounded_by_X (β u) (C * Real.exp (C * u.im))
def exponential_bound_from_hypotheses_good_uniformization_hypotheses : Prop := orbit_decomposition_axioms → matrix_entry_growth_bound → exponential_growth_bound_good_uniformization_hypotheses
def analytic_function_subalgebra_membership : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data G m) P (f : finset_inr_univ G → m), ideal_is_prime_zero_locus U P → IsPreconnected U.Ω →
  (∀ j, algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (extend_action γ v) = φ v) → chain_and_tails_property U φ → algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) φ
def subalgebra_membership_from_hypotheses : Prop := finite_algebraic_independence_extraction_symmetric_matrix_foundation_2 → common_multiple_existence_symmetric_matrix_foundation_3 → analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → matrix_quadratic_form_bounds.good_uniformization_hypotheses.zero_sum_existence → solve_linear_system → zmod_two → uniform_scaling_bound → lift_decomposition_property → invariant_function_dependence → analytic_function_subalgebra_membership
def inverse_coefficient_subalgebra : Prop := ∀ g r M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ 𝒰, growth_param_conditions 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : proper_analytic_action_data (g + r) (Option (coefficient_sum_type g r M)),
  is_standard_chart U c₀ 𝒰 → is_good_uniformization U → ∃ 𝓜 : Subalgebra ℂ (upper_triangle_function (g + r) → ℂ), (∀ F, is_polynomially_bounded_analytic F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, chain_and_tails_property U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : finset_inr_univ (g + r) → coefficient_sum_type g r M), ideal_is_prime_zero_locus U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → analytic_subalgebra_conditions U (fun p => some (f p)) 𝓜
def inverse_subalgebra_from_hypotheses : Prop := theta_series_lie_algebra.germ_valuation_axioms → nonzero_set_preconnected → reduced_equiv_property → norm_polynomial_growth_bound → exponential_growth_bound_good_uniformization_hypotheses → analytic_function_subalgebra_membership → inverse_coefficient_subalgebra
def derivation_action_on_special_element : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ transcendence_flatness_framework g, ∃ y : Fin g → separating_model_data g M,
    (of fun j a => tau_shifted_sum (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : multiplicative_submultiplicative g) (ε : ℤ), ε = 1 ∨ ε = -1 → approx_mod_integer (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ transcendence_flatness_framework g, ∀ c₀ c : separating_model_data g M,
    rational_theta_series M (sym v) c₀ • tau_shifted_sum (sym (extend_action γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * rational_theta_series M (sym (extend_action γ v)) c₀) • (den γ.1 (sym v) *ᵥ tau_shifted_sum (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def determinant_property_from_hypotheses : Prop := pushout_property → theta_analyticity_and_derivative → commutator_relation_e_d → commutator_relation_h_d → derivation_action_on_special_element
def structure_jordan_hom_data {g r : ℕ} (M : ℕ) (c₀ : separating_model_data g M) (y : Fin g → separating_model_data g M) (c : Fin r → separating_model_data g M) (v : upper_triangle_function (g + r)) : triplet_structure (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => tau_shifted_sum (delta_i (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / rational_theta_series M (delta_i (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.proportional_entries_from (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (restrict_upper (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def equivariant_determinant_ratio_property : Prop := ∀ g r M L c 𝒯, good_function_structure_probabilistic_independence_bounds g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → separating_model_data g M),
  (∀ γ ∈ star_preserves_lie_bracket g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, rational_theta_series M (delta_i (sym v)) c₀ ≠ 0 →
    structure_jordan_hom_data M c₀ y k (extend_action γ v) = ε • (den γ.1 (sym v) * structure_jordan_hom_data M c₀ y k v)) ∧
  (∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, rational_theta_series M (delta_i (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => tau_shifted_sum (delta_i (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (structure_jordan_hom_data M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ star_preserves_lie_bracket g r L, ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r,
    rational_theta_series M (delta_i (sym (extend_action γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * rational_theta_series M (delta_i (sym v)) c₀ ^ (2 * n)
def main_hypothesis_chain_good_uniformization_hypotheses : Prop := symplectic_action_axiom → symplectic_embedding_axioms → orbit_decomposition_axioms → group_action_analytic_cocycle → fderiv_denominator_identity → theta_series_lie_algebra.germ_valuation_axioms → measurable_bounded_measurable_bounded_integrability → reduced_equiv_property → derivation_action_on_special_element → equivariant_determinant_ratio_property
def invariant_function_existence : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data G m) (f : finset_inr_univ G → m) 𝓜, analytic_subalgebra_conditions U f 𝓜 →
  ∀ (W : upper_triangle_function G → triplet_structure G) (ι : upper_triangle_function G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (extend_action γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (extend_action γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (extend_action γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : analytic_connection_data U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.tower_fixed_subgroup v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (extend_action γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.tower_fixed_subgroup (extend_action γ v) = ε • (coord_is_special ℂ γ * C.tower_fixed_subgroup v)
def invariant_existence_hypotheses : Prop := group_action_analytic_cocycle → fderiv_denominator_identity → triangular_action_conditions → invariant_function_existence
def analytic_extension_property_good_uniformization_hypotheses : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : proper_analytic_action_data G m) (δ : upper_triangle_function G → ℂ) (ψ : upper_triangle_function G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (extend_action γ v) = δ v ∧ ψ (extend_action γ v) = ψ v) →
    ∃ U' : proper_analytic_action_data G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def differentiable_implies_analytic_good_uniformization_hypotheses : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def local_chart_reduction : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data G m) v1 (C : analytic_connection_data U v1) (δ : upper_triangle_function G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → algebraic_dependence_symmetric_matrix_foundation C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (extend_action γ v) = δ v ∧ ∀ k, C.B k (extend_action γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : proper_analytic_action_data G (Fin n)) (C' : analytic_connection_data U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.tower_fixed_subgroup = C.tower_fixed_subgroup ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def chart_reduction_hypotheses : Prop := triangular_action_conditions → analytic_extension_property_good_uniformization_hypotheses → local_chart_reduction
def preconnected_periodic_point : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data G m) (f : finset_inr_univ G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, ideal_is_prime_zero_locus U P
def periodic_point_hypotheses : Prop := analytic_zariski_dense_extension → analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → zmod_two → preconnected_periodic_point
def finite_cover_existence_good_uniformization_hypotheses : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (c₀ : coefficient_sum_type g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (chart_data_structure g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def grand_hypothesis_chain : Prop := base_data_existence_prop → theta_series_lie_algebra.germ_valuation_axioms → measurable_bounded_measurable_bounded_integrability → rational_point_modular_growth → reduced_equiv_property → injective_fderiv_and_chart_existence → inverse_coefficient_subalgebra → derivation_action_on_special_element → equivariant_determinant_ratio_property → invariant_function_existence → local_chart_reduction → preconnected_periodic_point → finite_cover_existence_good_uniformization_hypotheses

end theta_series_lie_algebra.good_uniformization_hypotheses
