import Proofs.galois_descent_vanishing_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation lattice_reindexing_linear_maps T_structure)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def odd_prime_quadratic_form_condition : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ symm_implies g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : real_matrix g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → good_basis_data O.valuation l (fun x => s * theta_function_evaluation_at_scaled_point (2 * l) τ x) →
  matrix_entries_regulated 32 a → matrix_entries_regulated 32 b → approx_mod_integer (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  approx_mod_integer (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * theta_function_evaluation_at_scaled_point (2 * l) τ (a *ᵥ x) - κ * (s * theta_function_evaluation_at_scaled_point (2 * l) τ (b *ᵥ x))) < 1) →
  approx_mod_integer (32 * l) a b ∨ approx_mod_integer (32 * l) a (-b)
def lie_algebra_commutation_condition : Prop := ∀ g σ (τ : valuation_ring_structure g) u (𝔥 : Lie g) N₀ v, is_Galois_equivariant_pair σ τ τ u → matrix_entries_regulated 4 (u 4) → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : real_matrix g ℤ, approx_mod_integer N (u N * A) (B * u N) → approx_mod_integer N (u N * primrec_fst_of_tuple v A) (primrec_fst_of_tuple v B * u N)
def algebraic_independence_valuation_existence : Prop := ∀ g M m, growth_parameters g M → ∀ (I : index_data_structure g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  tale_point_data I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → valuation_ring_contraction O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → universal_condition l v v' (S I.ζ) (S I.z) (unit_is_type_fn l c₀ τ) (unit_is_type_fn l c₀ τ') O (.inl a : adic_completion_fundamentals g M)
def minimal_valuation_divisibility : Prop := ∀ g M, growth_parameters g M → ∀ (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) (k : field_structure_def) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ matrix_commutator_condition l v N ∧ ∀ a η D j, quasi_norm_structure l z (unit_is_type_fn l c₀ τ) O a η D j → packed_recurrence l N s a D j
def valuation_transfer_algebraically_closed : Prop := ∀ g M m n, growth_parameters g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : field_data g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), enriched_data I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.density_condition_good_points_density I c₀ l ξ → G.embedding_conditions c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  universal_condition l v v' (S I.ζ) (S I.z) (unit_is_type_fn l c₀ τ) (unit_is_type_fn l c₀ τ') w t → linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → bounded_prime_ideal T (G.K T ξ) ev w O → (t.isLeft → combined_approximation_property_number_theoretic_transfer (ξ I.ζ) G.U G.U' O) →
  matroid_structure_entropy_decomposition_determinant_2 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def valuation_bound_under_galois : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (kernel_sub T) L) [FiniteDimensional (kernel_sub T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), cone_data_transcendence_cone_existence S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ over_element_in_subring T →
  linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ i₀)) < 1 → bounded_prime_ideal T E ev w (prime_subgroup O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def height_inequality_with_valuation_constraints : Prop := ∀ (k : field_structure_def) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def reduction_valuation_descent : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  cone_data_transcendence_cone_existence S X Z T ξ ev N → 1 ≤ B → lattice_reindexing_linear_maps T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def self_product_condition : Prop := ∃ c : ℕ, ∀ Y sc_reaches_class : ℕ, 2 ≤ Y → 0 < sc_reaches_class → sc_reaches_class ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ sc_reaches_class
def height_property_from_product_bound : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def ramified_prime_nontrivial_automorphism : Prop := ∀ (k : field_structure_def) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ ∃ a ∈ k, σ a ≠ a
def existence_of_theta_decomposition : Prop := ∀ (k : field_structure_def) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → valuation_ring_contraction O σ →
  ∃ σ', valuation_ring_contraction O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def omitted_set_continuity : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def height_ratio_and_field_map_bounds : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def main_conjecture_chain_1_number_theoretic_transfer : Prop := prime_ideal_existence_main → iteration_data_exists → bounded_solution_property_number_theoretic_transfer → intermediate_field_generation → subgroup_bound_via_pairing → reduction_condition_transcendence_bounded_freeness → valuation_embedding_counting → analytic_growth_rate_existence → valuation_growth_ordering → cocycle_vanishing → solution_space_is_ideal → transcendence_basis_coefficient_relations → pair_containment_implies → cardinality_bound_via_normal_subgroup → cardinality_bound_union_of_parts_number_theoretic_transfer →
  galois_height_theory → not_implies_x → main_valuation_congruence_result → good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.group_action_analytic_cocycle → good_uniformization_hypotheses.galois_module_decomposition → theta_abelian_variety_heights
def closure_transfer_implication : Prop := linear_recurrence_and_polynomial_bounds.nonvanishing_or_specialization_dichotomy → linear_recurrence_and_polynomial_bounds.transcendence_degree_lower_bound_roth_type_height_bounds → linear_recurrence_and_polynomial_bounds.independent_elements_vanishing_transcendence_valuation_bounds → inductive_vanishing_transfer → theta_abelian_variety_heights → intermediate_field_generation → cocycle_vanishing → valuation_transfer_algebraically_closed → valuation_bound_under_galois → reduction_valuation_descent → height_inequality_with_valuation_constraints → self_product_condition → list_extension_existence
def main_conjecture_chain_3 : Prop := list_extension_existence → algebraic_independence_valuation_existence → minimal_valuation_divisibility → existence_of_theta_decomposition → omitted_set_continuity → height_ratio_and_field_map_bounds → spec_condition_a → gram_matrix_determinant → transcendence_basis_derivation_transfer → prime_sum_vs_height_bound
def main_conjecture_chain_4 : Prop := covering_set_existence_property → field_automorphism_compatibility → matrix_bound_from_data.bounded_N_property → log_height_upper_bound_number_theoretic_transfer → height_property_from_product_bound → ramified_prime_nontrivial_automorphism → prime_sum_vs_height_bound → bilinear_form_shift_operator.uniform_scaling_bound → field_descent_valuation → matrix_bound_from_data.number_theoretic_transfer
end matrix_quadratic_form_bounds.number_theoretic_transfer
