import Proofs.iterated_power_tower
import Proofs.number_theoretic_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bounded_height_statement : Prop := ∀ g M m n, growth_parameters g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  enriched_data I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  choice_admissibility τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (sc_reaches_class : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < sc_reaches_class ∧ sc_reaches_class ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → X ^ c < l →
    ∃ (G : field_data g L) (eval2_vanishing_specialized : integral_closure_with_rationals T →+* ℂ) (O : ValuationSubring L), enriched_data I c₀ t τ τ' S X Z T ξ eval2_vanishing_specialized N ∧
      G.density_condition_good_points_density I c₀ l ξ ∧ G.embedding_conditions c₀ l (val eval2_vanishing_specialized) τ τ' ∧ separates_points_by_algebra_maps T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → combined_approximation_property_number_theoretic_transfer (ξ I.ζ) G.U G.U' (prime_subgroup O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[kernel_sub T] L), B.card * K ≤ c * Module.finrank (kernel_sub T) (G.K T ξ) ∧ truncation_cone_approximation O B ∧
        ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 →
          matroid_structure_entropy_decomposition_determinant_2 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (prime_subgroup O σ) t → project_x (G.K T ξ) σ ∈ B
def height_bound_over_number_field_number_theoretic_transfer : Prop := ∀ g M m, growth_parameters g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 30 R₀ ∧
  ∀ (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (t : adic_completion_fundamentals g M) (τ τ' : valuation_ring_structure g)
  (k : field_structure_def) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (v' : ℕ → indexed_function g ℤ) (𝒬 : Finset ℕ),
  tale_point_data I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → universal_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (unit_is_type_fn l c₀ τ) (unit_is_type_fn l c₀ τ') O t) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def main_bessel_function_bound : Prop := ∀ g M, growth_parameters g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 34 R₀ ∧
  ∀ (τ : valuation_ring_structure g) (k : field_structure_def) [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (y : extended_index_type_sieve_bilinear_intersection_axioms g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = boltzmann_factor M c₀ τ c) →
  lie_ideal_commutator_condition 𝔥 τ → is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ ∃ c, σ (y c) ≠ y c) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end matrix_quadratic_form_bounds.number_theoretic_transfer
