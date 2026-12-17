import Proofs.inductive_framework_bounds
import Proofs.height_evaluation_bounds

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer independent_pair_structure germ_implicit_function unit_criterion_property)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_bound_from_witness)
open Fintype (card)

def growth_bound_condition_field_jacobian_criterion_main : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), field_lifting_and_implicit_function a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (algebraic_independence_bounding.matrix_word_data.ideal_scaling_transfer.height_bound_coefficient_height_bounds_evaluation G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def main_theorem_hypothesis_bundle_field_jacobian_criterion_main : Prop := degree_function_properties → height_discriminant_bounds →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ independent_pair_structure (σ ⊕ ν) φ) ℤ)
    (num : germ_implicit_function ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  unit_criterion_property 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → decomposition_existence_property 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), (∀ g, c' (some g) = c' none * c g) → decomposition_existence_property 𝒜 p n k e c →
    ∀ (τ : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, decomposition_data_divisor_weight_renamings p _ n (specialize c' den) (fun l => specialize c' (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), height_bound_constant_def F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (w_measure ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ log_house (n' f s) ≤ w_measure ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ log_house (w f s i) ≤ w_measure) ∧
      (∀ f, log_house (y f) ≤ ν₁ ∧ log_house (g f) ≤ N * J) ∧ w_measure ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ log_house U ≤ N * J ∧ M ≠ 0 ∧
      log_house M ≤ N * height_bound_constant_def F ∧ log_house μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * w_measure + logarithmic_height_sum_diophantine_approximation_framework_2 β a b / finrank ℚ F ≤ local_height_weight U + N * height_bound_constant_def F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    solution_size_constraints den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ local_height_weight (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k' < p → IsUnit (s M) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0))
        τ γ' e k') →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer e (r * J) fun i => z (.inl (independent_pair_structure.embed_option_sigma i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  equal_sums_powers_main.main_estimate_condition 𝒜 I e B' δ C r ρ

def theorem_implication_chain_field_jacobian_criterion_main : Prop := growth_bound_condition_field_jacobian_criterion_main → main_theorem_hypothesis_bundle_field_jacobian_criterion_main → step_input_to_final

theorem final_theorem_field_jacobian_criterion_main (levels : growth_bound_condition_field_jacobian_criterion_main) (conclusion : main_theorem_hypothesis_bundle_field_jacobian_criterion_main)
    (parts : theorem_implication_chain_field_jacobian_criterion_main) : step_input_to_final :=
  parts levels conclusion

end bounded_height_framework.field_jacobian_criterion_main
