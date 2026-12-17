import Proofs.iterated_power_tower
import Proofs.number_theoretic_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bounded_le_260_statement : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  quaternion_structure I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  choice_admissibility τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (sc_reaches_class : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < sc_reaches_class ∧ sc_reaches_class ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → X ^ c < l →
    ∃ (G : field_data g L) (eval2_vanishing_specialized : integral_closure_with_rationals T →+* ℂ) (O : ValuationSubring L), quaternion_structure I c₀ t τ τ' S X Z T ξ eval2_vanishing_specialized N ∧
      G.base_change_data I c₀ l ξ ∧ G.compat_2 c₀ l (val eval2_vanishing_specialized) τ τ' ∧ good_element_structure_valuation_integral_closure_convergence T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → etale_mod_p_lifting (ξ I.ζ) G.U G.U' (filter_add_step O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[kernel_sub T] L), B.card * K ≤ c * Module.finrank (kernel_sub T) (G.K T ξ) ∧ truncation_cone_approximation O B ∧
        ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 →
          matroid_structure_entropy_decomposition_determinant_4 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (filter_add_step O σ) t → lift_zmod_equidistribution_approximation (G.K T ξ) σ ∈ B
def bounded_le_320_statement : Prop := ∀ g M m, OpSubgroupStructure g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 30 R₀ ∧
  ∀ (I : index_data_structure g M m) (c₀ : separating_model_data g M) (t : weight_decomposition_data g M) (τ τ' : triplet_structure g)
  (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (v' : ℕ → indexed_function g ℤ) (𝒬 : Finset ℕ),
  shift_le_x I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → symplectic_family_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (pair_well_formed l c₀ τ) (pair_well_formed l c₀ τ') O t) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def main_bessel_function_bound : Prop := ∀ g M, OpSubgroupStructure g M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 34 R₀ ∧
  ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions) [NumberField k] (c₀ : separating_model_data g M) (y : separating_model_data g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), monotone_predicate_le M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c) →
  unimodular_closure_property 𝔥 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ ∃ c, σ (y c) ≠ y c) →
  choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end matrix_quadratic_form_bounds.number_theoretic_transfer
