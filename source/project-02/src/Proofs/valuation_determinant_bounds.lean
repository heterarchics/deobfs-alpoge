import Proofs.local_ring_bundle_struct

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

set_option linter.unusedVariables false

def local_determinant_valuation_bound : Prop := ∀ (k ι J : Type) [Field k] [Fintype ι] [DecidableEq ι] [Fintype J] (β : Valuation k ℝ≥0)
  (A : Matrix ι J k) (B : Matrix J ι k), (∀ i j, β (A i j) ≤ 1) → (A * B).det ≠ 0 →
    ∃ σ : ι → J, Function.Injective σ ∧ β (A * B).det ≤ β (B.submatrix σ id).det

def matrix_det_block_formula : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r n : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (Λ : Fin n → Fin s × Fin s → k) (θ : ℝ), 0 ≤ θ → (∀ j π, β (Λ j π) ≤ 1) →
  (∀ a j, β (∑ π, conditional_on_K_parameters b (u a) π * Λ j π) ≤ Real.exp θ) → ∀ (q : ℕ) (σ : Fin q → Fin r) (τ : Fin q → Fin n),
    β (Matrix.of fun i j => ∑ π, conditional_on_K_parameters b (u (σ i)) π * Λ (τ j) π).det ≤
      Real.exp (θ + sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u r - sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u 1)

def local_valuation_sup_preservation : Prop := ∀ (Ω V ι : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [Fintype ι] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : ι → V →ₗ[Ω] Ω), has_orthogonal_basis b ν W →
    has_orthogonal_basis b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W

def local_unit_determinant_selection_localization_main_results_3 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (q r : ℕ) (m : Fin r → Fin q → k),
  (∀ a j, β (m a j) ≤ 1) → (∀ c : Fin q → k, (∀ j, β (c j) ≤ 1) → (∀ a, β (∑ j, c j * m a j) < 1) → ∀ j, β (c j) < 1) →
    ∃ σ : Fin q → Fin r, β (Matrix.of fun i j => m (σ i) j).det = 1

def local_drop_valuation_bound : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)
  (W : Submodule Ω V) (r : ℕ) (ξ : Fin r → V →ₗ[Ω] Ω) (y : ℝ), has_orthogonal_basis b ν W → (∀ (q : ℕ) (σ : Fin q → Fin r)
    (e : Fin q → V), (∀ j, e j ∈ W ∧ ν (e j) ≤ 1) → b (Matrix.of fun i j => ξ (σ i) (e j)).det ≤ Real.exp y) →
      drop ν (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W ≤ y

def basis_element_not_in_span : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (m : ι → ι → L), (∀ i, m i i ≠ 0) →
  ∃ l : ι → L, ∀ j, ∑ i, l i * m i j ≠ 0

def local_graded_module_axiom : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ n : ℕ,
  (∀ q, q ∈ bounded_degree_set X b n ↔ ∀ β, q * M.gen X β ^ n ∈ M.computable_with_exp_bound β) ∧ has_orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) (X.R n 0) ∧
  bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (bounded_degree_set X b n) ⊆ bounded_degree_set X b n ∧ ∀ n', cross_product_finset (bounded_degree_set X b n) (bounded_degree_set X b n') ⊆ bounded_degree_set X b (n + n')

def local_ideal_axiom : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, (∀ a, par_span_condition M (S.H_dominates_image β) a ↔ par_span_condition M β a) ∧ par_span_condition M β 0 ∧
  (∀ a a', par_span_condition M β a → par_span_condition M β a' → par_span_condition M β (a + a')) ∧ (∀ a ∈ M.computable_with_exp_bound β, ∀ a', par_span_condition M β a' → par_span_condition M β (a * a')) ∧
  (∀ a, par_span_condition M β a → a ∈ M.computable_with_exp_bound β ∧ M.ev β a = 0) ∧ (∀ c : Ω, b c ≤ 1 → ∀ a ∈ M.computable_with_exp_bound β, c • a ∈ M.computable_with_exp_bound β) ∧
  (∀ a ∈ M.computable_with_exp_bound β, ∀ a' ∈ M.computable_with_exp_bound β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧ M.ev β (a * a') = M.ev β a * M.ev β a') ∧
  (β ∈ S.count_in_N → ∀ a ∈ M.computable_with_exp_bound β, ∀ a' ∈ M.computable_with_exp_bound β, M.red β.1 (M.par β * a + M.par (S.H_dominates_image β) * a') =
    M.red β.1 (M.par β) * M.red β.1 a)

def valuation_zero_splitting : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.count_in_N, ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.computable_with_exp_bound β,
  b (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ (par_span_condition M β a ↔ b (l a) ≤ M.v (S.H_dominates_image β).1 (M.par β))

def local_division_axiom : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.count_in_N, ∀ h ∈ M.computable_with_exp_bound β, ∀ μ : Ω,
  M.v (S.H_dominates_image β).1 h ≤ b μ → ∃ g ∈ M.computable_with_exp_bound β, ∃ a ∈ M.computable_with_exp_bound β, h = μ • g + M.par β * a

def derivation_full_space_bound : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.computable_with_exp_bound β, M.gen X β * X.D a ∈ M.computable_with_exp_bound β ∧
  (β ∈ S.count_in_N → par_span_condition M β (M.gen X β * X.D a))

def local_reduction_compatibility_axiom : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.computable_with_exp_bound β,
  (β.2.to_fin_conversion (M.red β.1 a) = 1 → adelic_transcendence_setup β (M.red β.1 (M.gen X β * X.D a))) ∧
  (β ∈ S.count_in_N → β.2.upper_tail_sup 2 (M.red β.1 a) → β.2.upper_tail_sup 2 (M.red β.1 (M.gen X β * X.D a)))

def loc_combined_15_7_condition : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ φ ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (derivative_span_set X b), φ ∈ bounded_degree_set X b 15 ∧ ∀ β ∈ S.count_in_N, par_span_condition M β (φ * M.gen X β ^ 15)) ∧
  ∀ a ∈ bounded_degree_set X b 7, ∀ a' ∈ bounded_degree_set X b 7, ∀ β, (β.2.val (construct_germ X M 7 β a) ≠ 0 → β.2.to_fin_conversion (construct_germ X M 7 β a') = 1 →
    adelic_transcendence_setup β (construct_germ X M 15 β (a * X.D a' - a' * X.D a))) ∧
    (β ∈ S.count_in_N → β.2.upper_tail_sup 2 (construct_germ X M 7 β a') → β.2.upper_tail_sup 2 (construct_germ X M 15 β (a * X.D a' - a' * X.D a)))

def loc_approximation_on_independent_set : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (E : Finset S.dependent_pair_type) (n : ℤ) (l : S.dependent_pair_type → L), S.degree_parity_condition →
  E ⊆ S.two_element_finset → (∀ β ∈ E, S.tail_span β ∉ E) → 2 ≤ n → ∃ y ∈ S.poly_degree_bound_structure n 0, ∀ β ∈ E, β.2.val (y β.1 * S.gen β ^ n) = l β

def loc_nonvanishing_and_unit_at_gamma : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (γ : S.dependent_pair_type) (n : ℤ), 0 < S.d γ.1 →
  (3 ≤ n → γ ∉ S.count_in_N → ∃ y ∈ S.poly_degree_bound_structure n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0) ∧
  (7 ≤ n → ∃ y ∈ S.poly_degree_bound_structure n 0, γ.2.to_fin_conversion (y γ.1 * S.gen γ ^ n) = 1 ∧ ∀ β ∈ S.count_in_N, β ≠ γ → β.2.upper_tail_sup 2 (y β.1 * S.gen β ^ n))

def loc_nonvanishing_at_gamma : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (γ : S.dependent_pair_type) (n : ℤ), S.degree_parity_condition → 3 ≤ n →
  ∃ y ∈ S.poly_degree_bound_structure n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0

def height_condition_complex : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ n : ℕ,
  (3 ≤ n → ∀ γ : S.dependent_pair_type, ∃ s ∈ bounded_degree_set X b n, γ.2.val (construct_germ X M n γ s) ≠ 0) ∧
  (2 ≤ n → ∀ E ⊆ S.two_element_finset, (∀ β ∈ E, S.tail_span β ∉ E) → ∀ l : S.dependent_pair_type → L, ∃ s ∈ bounded_degree_set X b n,
    ∀ β ∈ E, β.2.val (construct_germ X M n β s) = l β) ∧
  (7 ≤ n → ∀ γ : S.dependent_pair_type, 0 < S.d γ.1 → ∃ s ∈ bounded_degree_set X b n, γ.2.to_fin_conversion (construct_germ X M n γ s) = 1 ∧
    ∀ β ∈ S.count_in_N, β ≠ γ → β.2.upper_tail_sup 2 (construct_germ X M n β s))

def global_zeta_properties : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ n ≥ 2, ∀ E, single_map_equivalence_data S E → ∀ β ∈ E,
  ∃ g ∈ bounded_degree_set X b n, ∀ β' ∈ E, par_span_condition M β' (g * M.gen X β' ^ n - if β' = β then 1 else 0)

def loc_existence_of_good_model : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ μ : Ω, μ ≠ 0 → b μ < 1 →
  (∀ β ∈ S.count_in_N, neg_log (b μ) < M.edge_length β) → ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S') (T : Set S'.ι),
    good_model b M' ∧ derivation_on_polynomial_ring M' T (neg_log (b μ))

def loc_compatibility_under_morphism : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : galois_frame_structure L) (M : reduction_problem_data Ω F S)
  (M' : reduction_problem_data Ω F S') (e : M'.model_morphism_structure M) (T : Set S.ι), (∀ i ∈ T, S.val i = 2) →
  (∀ β, e.up (S'.H_dominates_image β) = S.next T (e.up β)) → (∀ i', e.ι i' ∉ T) →
    (∀ β, β ∈ S'.count_in_N ↔ e.up β ∈ S.count_in_N) ∧ ∀ i, S'.d i = S.d (e.ι i)

def loc_finite_set_approximation : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ T (μ : Ω), μ ≠ 0 → b μ < 1 → derivation_on_polynomial_ring M T (neg_log (b μ)) →
  ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S') (E : Finset S'.dependent_pair_type), good_model b M' ∧ measure_small_structure b M' E μ

def noncontracting_embedding : Prop := uniformly_for_all_frames fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus_2 Ω F → ∀ η > (0 : ℝ),
  ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) (E : Finset S.dependent_pair_type) (μ : Ω), full_reduction_structure_axioms X b M ∧ measure_small_structure b M E μ ∧ neg_log (b μ) ≤ η

def loc_base_change_generator_preservation : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.dependent_pair_type) (c : S.dependent_pair_type → Ω) (C : E → is_data_bundle L Ω F)
  (I : S.involution_structure C) sp p, S.is_independent_set E → (∀ e : E, is_valid_configuration b M e.1 (c e.1) (C e)) → indexed_family_extension_property M I sp p → good_model b (M.extend_model_from_indexed_family I sp p) →
    (∀ β, (M.extend_model_from_indexed_family I sp p).gen X (S.sum_map_inl_x C β) = M.gen X β) ∧ ∀ e : E, ∀ a ∈ M.computable_with_exp_bound e.1,
      par_span_condition (M.extend_model_from_indexed_family I sp p) (S.sum_map_inl_x C e.1) a ↔ ∃ e₀, b e₀ ≤ b (c e.1) ∧ par_span_condition M e.1 (a - algebraMap Ω F e₀)

def loc_nonvanishing_preservation_under_base_change : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.dependent_pair_type) (c : S.dependent_pair_type → Ω) (C : E → is_data_bundle L Ω F)
  (I : S.involution_structure C) sp p, S.is_independent_set E → (∀ e : E, is_valid_configuration b M e.1 (c e.1) (C e)) → indexed_family_extension_property M I sp p → ∀ (e : E) l (n : ℕ),
    ∀ s, s * M.gen X e.1 ^ n ∈ M.computable_with_exp_bound e.1 → e.1.2.val (construct_germ X M n e.1 s) ≠ 0 →
      (S.inject_extended_element C e l).2.val (construct_germ X (M.extend_model_from_indexed_family I sp p) n (S.inject_extended_element C e l) s) ≠ 0

def loc_quadratic_approximation_transfer : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ (P : Finset S.dependent_pair_type) (c : S.dependent_pair_type → Ω), good_model_structure_scheme_height_bounds X b M P →
  S.is_independent_set P → (∀ β ∈ P, M.approx_condition_D b β (c β)) → ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S') (P' : Finset S'.dependent_pair_type),
    good_model_structure_scheme_height_bounds X b M' P' ∧ ∀ φ, φ ∈ special_element_set_scheme_height_bounds_3 X b M' P' ↔ φ ∈ bounded_degree_set X b 2 ∧
      ∀ β ∈ P, ∃ e, b e ≤ b (c β) ∧ par_span_condition M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)

def loc_valuation_pattern_at_neighbor : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, M.edge_length (S.tail_span β) < M.edge_length β →
  ∀ k, ∀ t ∈ bounded_degree_set X b k, par_span_condition M β (t * M.gen X β ^ k) → (S.tail_span β).2.to_fin_conversion (construct_germ X M k (S.tail_span β) t) = 1 →
    ∀ γ : S.dependent_pair_type, γ.1 = (S.H_dominates_image β).1 →
      M.lift_to_pair_construction Ω γ (t * M.gen X γ ^ k) = if γ = S.H_dominates_image β then 1 else if γ = S.H_dominates_image (S.tail_span β) then -1 else 0

def loc_expansion_in_terms_of_mu : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, M.edge_length (S.tail_span β) < M.edge_length β →
  ∀ k, ∀ t ∈ bounded_degree_set X b k, par_span_condition M β (t * M.gen X β ^ k) → (S.tail_span β).2.to_fin_conversion (construct_germ X M k (S.tail_span β) t) = 1 →
    ∀ μ : Ω, M.edge_length (S.tail_span β) = neg_log (b μ) →
      (∀ γ : S.dependent_pair_type, γ.1 = (S.H_dominates_image β).1 → γ ≠ S.H_dominates_image β → ∃ u ∈ M.computable_with_exp_bound γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u) ∧
      ∃ a ∈ M.computable_with_exp_bound β, ∃ g ∈ M.computable_with_exp_bound β, M.ev β g ≠ 0 ∧ t * M.gen X β ^ k = M.par β * a + M.par (S.H_dominates_image β) * μ • g

def loc_degree15_nonvanishing_on_complement : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ Z : Finset S.dependent_pair_type, (∀ γ ∈ Z, 0 < S.d γ.1) →
  ∃ s ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (derivative_span_set X b), (∀ γ ∈ Z, adelic_transcendence_setup γ (construct_germ X M 15 γ s)) ∧ ∀ β ∈ S.count_in_N, β ∉ Z → β.2.upper_tail_sup 2 (construct_germ X M 15 β s)

def injective_mapping_existence : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ E ⊆ S.two_element_finset,
  ∃ s ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (derivative_span_set X b), ∃ t ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (derivative_span_set X b), frame_branch_points_bound X b M E 15 s t

def local_valuation_transfer : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ k s t, measure_small_structure b M E μ → frame_branch_points_bound X b M E k s t →
  ∀ γ, ∀ a ∈ M.computable_with_exp_bound γ, (γ ∈ E ∨ S.H_dominates_image γ ∈ E → par_span_condition M γ a) → valid_transition X M γ k s t (μ • a)

def local_decomposition_condition : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ k n, k + 2 ≤ n → ∀ s ∈ bounded_degree_set X b k,
  ∀ t ∈ bounded_degree_set X b k, s ≠ 0 → ∀ μ : Ω, b μ ≤ 1 → (∀ γ ∉ S.count_in_N, valid_transition X M γ k s t (algebraMap Ω F μ)) →
    ∀ f, (∀ γ, valid_transition X M γ k s t (f * M.gen X γ ^ (k + n))) →
      ∃ u ∈ bounded_degree_set X b n, ∃ v ∈ bounded_degree_set X b n, μ • f = s * u + t * v

def Span : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, measure_small_structure b M E μ → ∀ f ∈ bounded_degree_set X b 32,
  (∀ β ∈ E, par_span_condition M β (f * M.gen X β ^ 32)) → μ ^ 2 • f ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (cross_product_finset (derivative_span_set X b) (bounded_degree_set X b 17))

def local_approximation_extension : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ E, single_map_equivalence_data S E → ∀ A ⊆ bounded_degree_set X b 2,
  ∀ φ ∈ bounded_degree_set X b 2, (∀ β ∈ E, ∃ a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A, par_span_condition M β ((φ - a) * M.gen X β ^ 2)) → ∀ g ∈ bounded_degree_set X b 30,
    ∃ f ∈ bounded_degree_set X b 32, (∀ β ∈ E, par_span_condition M β (f * M.gen X β ^ 32)) ∧ φ * g - f ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (cross_product_finset A (bounded_degree_set X b 30))

def local_finite_subset_existence : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, measure_small_structure b M E μ → ∀ A ⊆ bounded_degree_set X b 2, A.Finite →
  ∃ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S') (P : Finset S'.dependent_pair_type), good_model_structure_scheme_height_bounds X b M' P ∧ A ⊆ special_element_set_scheme_height_bounds_3 X b M' P ∧
    ∀ φ ∈ special_element_set_scheme_height_bounds_3 X b M' P, ∀ β ∈ E, ∃ a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A, par_span_condition M β ((μ • φ - a) * M.gen X β ^ 2)

def local_small_valuation_existence : Prop := uniformly_for_all_frames fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus_2 Ω F → ∀ A ⊆ bounded_degree_set X b 2, A.Finite → ∀ η > (0 : ℝ),
  ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type) (μ : Ω), good_model_structure_scheme_height_bounds X b M P ∧ μ ≠ 0 ∧ b μ ≤ 1 ∧ neg_log (b μ) ≤ η ∧
    A ⊆ special_element_set_scheme_height_bounds_3 X b M P ∧ ∀ φ ∈ special_element_set_scheme_height_bounds_3 X b M P, ∀ g ∈ bounded_degree_set X b 30,
      μ • (φ * g) ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (cross_product_finset (derivative_span_set X b) (bounded_degree_set X b 17) ∪ cross_product_finset A (bounded_degree_set X b 30))

def local_radius_bound : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.count_in_N,
  has_orthogonal_basis b (norm_closure b (special_element_set_scheme_height_bounds_3 X b M P)) (X.R 2 0) ∧
    ∀ q ∈ X.R 2 0, norm_closure b (special_element_set_scheme_height_bounds_3 X b M P) q ≤ 1 ↔ q ∈ special_element_set_scheme_height_bounds_3 X b M P

def local_sum_bound : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, good_model_structure_scheme_height_bounds X b M P → ∀ (n : ℕ) (G : Fin n → F)
  (c : Fin n → Ω) (κ : Ω), κ ≠ 0 → b κ ≤ 1 → (∀ j, c j ≠ 0 ∧ b (c j) ≤ 1 ∧ c j • G j ∈ special_element_set_scheme_height_bounds_3 X b M P) →
    (∀ q ∈ bounded_degree_set X b 2, κ • q ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (.range G)) → ∑ β ∈ P, M.edge_length β ≤ n * neg_log (b κ) + ∑ j, neg_log (b (c j))

def local_linear_map_bound : Prop := uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type) (θ : ℝ), 0 ≤ θ → good_model_structure_scheme_height_bounds X β M P →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) → (∀ η ∈ special_element_set_scheme_height_bounds_3 X β M P, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    drop (norm_closure β (special_element_set_scheme_height_bounds_3 X β M P)) (norm_closure β (special_element_set_scheme_height_bounds_3 X β M P) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η))
      (X.R 2 0) ≤ θ + sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u r - sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u 1

def scale_params : Prop := uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => ∀ (w n : ℕ) (e : Fin n → F) (δ : ℝ) (κ : Ω), 0 < w →
  β κ * Real.exp δ ≤ 1 → witt_congruence_pair (weight_function_sieve_bilinear_intersection_axioms β) X b w e δ →
    (∀ j, κ • e j ∈ bounded_degree_set X β w) ∧ ∀ q ∈ bounded_degree_set X β w, κ • q ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms β) (.range e)

def local_multiplication_closure_localization_main_results : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (g ν : ℕ)
  (G : ∀ w, Fin (dim g w) → F) (q q' κ μ : Ω) (φ : F), b κ ≤ 1 → b μ ≤ 1 → b q' ≤ b q →
  (∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ bounded_degree_set X b w) ∧
    ∀ f ∈ bounded_degree_set X b w, κ • f ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (.range (G w))) → cross_product_finset (bounded_degree_set X b 2) (bounded_degree_set X b 30) ⊆ bounded_degree_set X b 32 →
  φ ∈ bounded_degree_set X b 2 → (∀ f ∈ bounded_degree_set X b 30, μ • (φ * f) ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (cross_product_finset (derivative_span_set X b) (bounded_degree_set X b 17) ∪
    cross_product_finset (.range fun j : Fin (dim g 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (bounded_degree_set X b 30))) →
      (μ * κ ^ 4) • φ ∈ special_element_set_scheme_height_bounds_2 (weight_function_sieve_bilinear_intersection_axioms b) X 7 17 G q ν

def matrix_determinant_product : Prop := local_determinant_valuation_bound
def valuation_det_bounds_elimination : Prop := valuation_determinant_characterization → local_determinant_valuation_bound → matrix_det_block_formula
def local_implication : Prop := combined_axioms_bundle → local_valuation_sup_preservation
def local_unit_determinant_selection_prop : Prop := local_unit_determinant_selection_localization_main_results_3
def orthogonal_basis_valuation : Prop := combined_axioms_bundle → local_valuation_sup_preservation → local_unit_determinant_selection_localization_main_results_3 → local_drop_valuation_bound
def ring_homomorphism_extension_prop : Prop := basis_element_not_in_span
def local_graded_module_axiom_implication : Prop := hypotheses → local_graded_module_axiom
def main_implication_11 : Prop := hypotheses → local_ideal_axiom
def local_implication_double_a : Prop := hypotheses → local_ideal_axiom → valuation_zero_splitting
def local_implication_double_b : Prop := hypotheses → local_ideal_axiom → local_division_axiom
def local_implication_double_c : Prop := hypotheses → local_ideal_axiom → derivation_full_space_bound
def local_implication_single_c : Prop := hypotheses → local_reduction_compatibility_axiom
def local_implication_chain_b : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → derivation_full_space_bound → local_reduction_compatibility_axiom → loc_combined_15_7_condition
def generator_power_valuation : Prop := hypotheses → loc_approximation_on_independent_set
def local_implication_single_e : Prop := hypotheses → loc_nonvanishing_and_unit_at_gamma
def local_triple_implication_a : Prop := hypotheses → loc_approximation_on_independent_set → loc_nonvanishing_and_unit_at_gamma → loc_nonvanishing_at_gamma
def local_triple_implication_b : Prop := hypotheses → loc_approximation_on_independent_set → loc_nonvanishing_and_unit_at_gamma → loc_nonvanishing_at_gamma → height_condition_complex
def local_five_hypothesis_implication : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → valuation_zero_splitting → height_condition_complex → global_zeta_properties
def local_single_implication_f : Prop := hypotheses → loc_existence_of_good_model
def local_single_implication_g : Prop := skeleton_axioms → loc_compatibility_under_morphism
def local_triple_implication_approximation : Prop := hypotheses → loc_compatibility_under_morphism → loc_finite_set_approximation
def local_four_hypothesis_implication : Prop := hypotheses → loc_existence_of_good_model → loc_finite_set_approximation → noncontracting_embedding
def local_triple_implication_base_change : Prop := hypotheses → local_ideal_axiom → valuation_zero_splitting → loc_base_change_generator_preservation
def loc_prop_4 : Prop := hypotheses → loc_nonvanishing_preservation_under_base_change
def loc_prop_5_localization_main_results_2 : Prop := hypotheses → local_graded_module_axiom → loc_base_change_generator_preservation → loc_nonvanishing_preservation_under_base_change → loc_quadratic_approximation_transfer
def loc_prop_6 : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → loc_valuation_pattern_at_neighbor
def loc_prop_7 : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → local_division_axiom → loc_valuation_pattern_at_neighbor → loc_expansion_in_terms_of_mu
def loc_prop_8 : Prop := hypotheses → basis_element_not_in_span → local_graded_module_axiom → local_ideal_axiom → loc_combined_15_7_condition → height_condition_complex → loc_degree15_nonvanishing_on_complement
def loc_prop_9 : Prop := hypotheses → local_graded_module_axiom → loc_combined_15_7_condition → loc_degree15_nonvanishing_on_complement → injective_mapping_existence
def loc_prop_10 : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → loc_expansion_in_terms_of_mu → local_valuation_transfer
def loc_prop_11 : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → local_decomposition_condition
def main_implication_10 : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → injective_mapping_existence → local_valuation_transfer → local_decomposition_condition → Span
def local_prop_six_hypothesis_implication : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → valuation_zero_splitting → global_zeta_properties → local_approximation_extension
def pair_implication_galois_bound : Prop := hypotheses → local_graded_module_axiom → local_ideal_axiom → valuation_zero_splitting → height_condition_complex → loc_quadratic_approximation_transfer → local_finite_subset_existence
def local_prop_seven_hypothesis_implication : Prop := hypotheses → local_graded_module_axiom → noncontracting_embedding → Span → local_approximation_extension → local_finite_subset_existence → local_small_valuation_existence
def local_prop_five_hypothesis_implication_b : Prop := hypotheses → local_valuation_sup_preservation → local_graded_module_axiom → valuation_zero_splitting → local_radius_bound
def det_valuation_perturbation_bounds : Prop := hypotheses → local_determinant_valuation_bound → local_graded_module_axiom → valuation_zero_splitting → local_sum_bound
def local_prop_single_hypothesis_implication : Prop := hypotheses → norm_compatibility_property
def local_prop_six_hypothesis_implication_d : Prop := hypotheses → matrix_det_block_formula → local_drop_valuation_bound → local_radius_bound → norm_compatibility_property → local_linear_map_bound
def implies_bounded_lifting : Prop := hypotheses → norm_compatibility_property → scale_params
def span_membership_valuation_bounds : Prop := local_multiplication_closure_localization_main_results
def local_prop_f_full_implication : Prop := hypotheses → height_condition_complex → norm_compatibility_property → local_linear_map_bound → derivation_bound_property_scheme_height_bounds
def local_prop_g_full_implication : Prop := hypotheses → local_graded_module_axiom → local_small_valuation_existence → local_sum_bound → local_linear_map_bound → scale_params → local_multiplication_closure_localization_main_results → main_inductive_property_scheme_height_bounds

end bounded_height_framework.scheme_height_bounds.Loc
