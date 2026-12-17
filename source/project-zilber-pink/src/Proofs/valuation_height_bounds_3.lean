import Proofs.galois_descent_vanishing_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def odd_prime_quadratic_form_condition : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ symm_implies g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : matrix_over g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → good_function_structure_probabilistic_independence_bounds O.valuation l (fun x => s * complex_span_of_rational_lattice (2 * l) τ x) →
  matrix_entrywise_polynomial_growth_bound 32 a → matrix_entrywise_polynomial_growth_bound 32 b → approx_mod_integer (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  approx_mod_integer (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * complex_span_of_rational_lattice (2 * l) τ (a *ᵥ x) - κ * (s * complex_span_of_rational_lattice (2 * l) τ (b *ᵥ x))) < 1) →
  approx_mod_integer (32 * l) a b ∨ approx_mod_integer (32 * l) a (-b)
def all_subsets_satisfy_property : Prop := ∀ g σ (τ : triplet_structure g) u (𝔥 : Lie g) N₀ v, is_Galois_equivariant_pair σ τ τ u → matrix_entrywise_polynomial_growth_bound 4 (u 4) → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : matrix_over g ℤ, approx_mod_integer N (u N * A) (B * u N) → approx_mod_integer N (u N * primrec_fst_of_tuple v A) (primrec_fst_of_tuple v B * u N)
def algebraic_independence_valuation_existence : Prop := ∀ g M m, OpSubgroupStructure g M → ∀ (I : index_data_structure g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  shift_le_x I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → valuation_ring_contraction O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → symplectic_family_condition l v v' (S I.ζ) (S I.z) (pair_well_formed l c₀ τ) (pair_well_formed l c₀ τ') O (.inl a : weight_decomposition_data g M)
def minimal_valuation_divisibility : Prop := ∀ g M, OpSubgroupStructure g M → ∀ (c₀ : separating_model_data g M) (τ : triplet_structure g) (k : vector_field_and_frame_conditions) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), monotone_predicate_le M k τ → rational_theta_series M τ c₀ ≠ 0 → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ nilpotent_triple l v N ∧ ∀ a η D j, bounded_by_s_class l z (pair_well_formed l c₀ τ) O a η D j → Q_symmetric l N s a D j
def valuation_transfer_algebraically_closed : Prop := ∀ g M m n, OpSubgroupStructure g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : index_data_structure g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : field_data g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), quaternion_structure I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.base_change_data I c₀ l ξ → G.compat_2 c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  symplectic_family_condition l v v' (S I.ζ) (S I.z) (pair_well_formed l c₀ τ) (pair_well_formed l c₀ τ') w t → linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → bounded_prime_ideal T (G.K T ξ) ev w O → (t.isLeft → etale_mod_p_lifting (ξ I.ζ) G.U G.U' O) →
  matroid_structure_entropy_decomposition_determinant_4 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def valuation_bound_under_galois : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (kernel_sub T) L) [FiniteDimensional (kernel_sub T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ over_element_in_subring T →
  linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ i₀)) < 1 → bounded_prime_ideal T E ev w (filter_add_step O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def height_inequality_with_valuation_constraints : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def main_axiom_system : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N → 1 ≤ B → lattice_reindexing_linear_maps T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def prime_nondivisor_existence : Prop := ∃ c : ℕ, ∀ Y sc_reaches_class : ℕ, 2 ≤ Y → 0 < sc_reaches_class → sc_reaches_class ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ sc_reaches_class
def subfield_integral_element : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def existence_of_c_n : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ ∃ a ∈ k, σ a ≠ a
def rational_point_approximation_bound : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → valuation_ring_contraction O σ →
  ∃ σ', valuation_ring_contraction O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def prime_field_extension : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def solution_set_linear_encoding : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def main_to_algebraic_independence : Prop := finite_chart_decomposition → function_growth_property → degree_bound_or_galois → intermediate_field_generation → tate_curve_property → galois_orbit_coverage → valuation_embedding_counting → analytic_growth_rate_existence → valuation_growth_ordering → cocycle_vanishing → solution_space_is_ideal → derivative_properties → parametric_extension_lemma → cardinality_bound_via_normal_subgroup → cardinality_bound_union_of_parts_number_theoretic_transfer →
  galois_height_theory → arith_frob_at_existence → nilpotent_monodromy_condition → good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.group_action_analytic_cocycle → good_uniformization_hypotheses.galois_module_decomposition → theta_abelian_variety_heights
def secondary_theorem_implication : Prop := linear_recurrence_and_polynomial_bounds.nonvanishing_or_specialization_dichotomy → linear_recurrence_and_polynomial_bounds.transcendence_degree_lower_bound_roth_type_height_bounds → linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation → inductive_vanishing_transfer → theta_abelian_variety_heights → intermediate_field_generation → cocycle_vanishing → valuation_transfer_algebraically_closed → valuation_bound_under_galois → main_axiom_system → height_inequality_with_valuation_constraints → prime_nondivisor_existence → list_extension_existence
def main_conjecture_chain_3 : Prop := list_extension_existence → algebraic_independence_valuation_existence → minimal_valuation_divisibility → rational_point_approximation_bound → prime_field_extension → solution_set_linear_encoding → spec_condition_a → gram_matrix_determinant → uniform_growth_bound → prime_sum_vs_height_bound
def main_conjecture_chain_4 : Prop := covering_set_existence_property → self_referential_minimal_divisor → gaussian_sum_period_domain.bounded_N_property → degree_bound_from_log_prime → subfield_integral_element → existence_of_c_n → prime_sum_vs_height_bound → bilinear_form_shift_operator.uniform_scaling_bound → field_descent_valuation → gaussian_sum_period_domain.number_theoretic_transfer
end matrix_quadratic_form_bounds.number_theoretic_transfer
