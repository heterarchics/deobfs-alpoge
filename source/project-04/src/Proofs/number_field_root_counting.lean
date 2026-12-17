import Proofs.place_valuation_weight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def bounded_degree_and_height_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L),
  ∃ τ A, S.good_subset_condition τ A

def kth_power_subalgebra_galois_action : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L) (τ : mobius_data K L)
  (A : Finset K), S.good_subset_condition τ A → ∃ relation_data_fast_growing_bounds_algebraic, S.witt_vanishing_criterion relation_data_fast_growing_bounds_algebraic

def sup_det_linear_independence : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L) (τ : mobius_data K L)
  (A : Finset K), S.good_subset_condition τ A → S.bounded_finite_set_condition_embedding_pair_weight_conditions τ

def root_counting_bound : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L) (τ : mobius_data K L)
  (product_finite_type : L[X][X]), transcendental_extension_class_derivation_conductor_valuation S.P.m product_finite_type → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < (S.on product_finite_type).card →
  ∃ search_witness : Finset (L × L), search_witness.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ∧ ∀ z, ev product_finite_type z = 0 → z ∉ search_witness →
    S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U → S.P.T * S.weight_of_pair τ z ≤ S.Λ.wt

def dense_pair_existence : Prop := ∀ (r : ℕ) (T : Finset ℂ), 2 ≤ r → 65 * r ≤ T.card → ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧
  r ≤ (T.filter fun x => ‖x - a‖ ≤ ‖a' - a‖).card ∧ r ≤ (T.filter fun x => 2 * ‖a' - a‖ ≤ ‖x - a‖).card

def ring_hom_row_transfer : Prop := ∀ (K : Type) [Field K] [NumberField K] (U : ℝ) (n : ℕ) (T : Finset K), (finrank ℚ K : ℝ) ≤ U →
  120 * U ≤ n → sigma_type_of_fin_pairs U n (T : Set K) → T.card < 65 * n ^ 2

def eval_fst_ring_hom : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L)
  (relation_data_fast_growing_bounds_algebraic product_finite_type : L[X][X]), S.witt_vanishing_criterion relation_data_fast_growing_bounds_algebraic → S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic product_finite_type → ∃ ρ, S.most_zeros_in_height_bound product_finite_type ρ

def euclidean_plane : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L)
  (relation_data_fast_growing_bounds_algebraic O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : mobius_data K L), S.conjugate_pair relation_data_fast_growing_bounds_algebraic O₁ O₂ ρ₁ ρ₂ →
  ∃ submodule_bound_def : Finset L, submodule_bound_def.card ≤ 3 * S.P.m * S.P.aux_expression ∧ ∀ x, x ∉ submodule_bound_def → ∀ n, iterated_splitting relation_data_fast_growing_bounds_algebraic (n + 2) x →
    normalization_structure O₁ O₂ x ∧ (∃ x', field_lifting_and_implicit_function O₁ O₂ x x' ∧ x' ≠ x) ∧ ∀ y ∈ cone_set O₁ x, S.simultaneous_height_weight_bound τ₁ τ₂ ρ₁ (x, y) ∧
      ∀ x' ∈ cone_set (swap O₂) y, S.simultaneous_height_weight_bound τ₁ τ₂ ρ₂ (x', y) ∧ iterated_splitting relation_data_fast_growing_bounds_algebraic n x'

def lie_adjugation_intertwining : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L)
  (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : mobius_data K L) (x y x' : L) (i : ℕ), 1 ≤ S.P.m * ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ S.P.m → i ≤ S.P.m →
  S.simultaneous_height_weight_bound τ₁ τ₂ ρ₁ (x, y) → S.simultaneous_height_weight_bound τ₁ τ₂ ρ₂ (x', y) →
  S.P.E * S.A.hh x ≤ (i + 1) * (12 * S.P.m * S.P.valuation_condition_at_variable) * S.U →
    S.P.E * S.A.hh x' ≤ (i + 2) * (12 * S.P.m * S.P.valuation_condition_at_variable) * S.U ∧ S.P.s₀ * S.A.hh x' ≤ S.U ∧
      S.P.T * S.weight_same_embedding τ₁ x x' ≤ 2 * S.Λ.wt ∧ S.P.T * S.weight_same_embedding τ₂ x x' ≤ 2 * S.Λ.wt

def weight_decomposition_proximity : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L)
  (relation_data_fast_growing_bounds_algebraic O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : mobius_data K L), S.conjugate_pair relation_data_fast_growing_bounds_algebraic O₁ O₂ ρ₁ ρ₂ → S.bounded_finite_set_condition_embedding_pair_weight_conditions τ₁ →
  ∃ F : Finset K, F.card ≤ S.P.fail ∧ ∀ x ∈ S.X, x ∉ F → ∃ approximable_set_matroid_filtration_valuation, S.transitive_closure_chain_bound O₁ O₂ τ₂ (S.s x) approximable_set_matroid_filtration_valuation

def valuation_integrality_spectral : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]) (approximable_set_matroid_filtration_valuation : Finset L), transcendental_extension_class_derivation_conductor_valuation m O₁ → transcendental_extension_class_derivation_conductor_valuation m O₂ →
  bivariate_swap_nat_degree O₁ * bivariate_nat_degree O₂ ≤ bivariate_nat_degree O₁ * bivariate_swap_nat_degree O₂ → (∀ v ∈ approximable_set_matroid_filtration_valuation, normalization_structure O₁ O₂ v ∧ ∀ v', field_lifting_and_implicit_function O₁ O₂ v v' → v' ∈ approximable_set_matroid_filtration_valuation) →
    ∑ v ∈ approximable_set_matroid_filtration_valuation, weighted_root_sum O₁ O₂ v = 0

def galois_descent_iterated_bounds : Prop := ∀ (L : Type) [Field L] [NumberField L] (O₁ O₂ : L[X][X]) (approximable_set_matroid_filtration_valuation : Finset L), approximable_set_matroid_filtration_valuation.Nonempty →
  (∀ v ∈ approximable_set_matroid_filtration_valuation, normalization_structure O₁ O₂ v ∧ (∃ v', field_lifting_and_implicit_function O₁ O₂ v v' ∧ v' ≠ v) ∧ ∀ v', field_lifting_and_implicit_function O₁ O₂ v v' → v' ∈ approximable_set_matroid_filtration_valuation) →
    ∃ v ∈ approximable_set_matroid_filtration_valuation, weighted_root_sum O₁ O₂ v ≠ 0

def valuation_decrease_under_map_main_implication_chains_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (G : L[X]) (T : Finset L) (f : L → L),
  G.natDegree < T.card → (∀ x ∈ T, G.eval x ≠ 0) → (∀ x ∈ T, ∀ a ∈ T, x ≠ a → w (f x - x) < w (x - a)) →
    ∃ x ∈ T, w (G.eval (f x) - G.eval x) < w (G.eval x)

def relation_counting_bound_main_implication_chains_2 : Prop := ∀ (α : Type) (Y : Finset α) (rel : α → α → Prop) (n c : ℕ), 1 ≤ c → 8 * c ≤ n → n ≤ 2 * Y.card →
  (∀ T ⊆ Y, T.card = c + 1 → ∃ x ∈ T, ∃ a ∈ T, x ≠ a ∧ rel x a) →
    n ^ 2 ≤ 64 * c * ((Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card

def log_height_inequality_main_implication_chains : Prop := ∀ (L ι : Type) [Field L] [NumberField L] (w : FinitePlace L) (p D M ν : ℕ) (I : Finset ι) (t : ι → L),
  p.Prime → w (p : L) < 1 → 1 ≤ M → (∀ i ∈ I, t i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, (minpoly ℚ (t i / t j)).natDegree ≤ D) →
  (∀ i ∈ I, (I.filter fun j => w (t j) = w (t i)).card ≤ ν) →
    I.card * -Real.log (w (p : L)) ≤ (2 * M + 1) * ν * -Real.log (w (p : L)) + D / M * ∑ i ∈ I, |Real.log (w (t i))|

def sum_log_place_bound_main_implication_chains_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (S : Finset (FinitePlace L)) (t : L),
  ∑ w ∈ S, |Real.log (w t)| ≤ 2 * logHeight₁ t

def ratio_approximation_bound_main_implication_chains : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
  (p D M c : ℕ) (Y : Finset K) (P Q : L[X]) (f : K → L), p.Prime → w (p : L) < 1 → 1 ≤ M → finrank ℚ K ≤ D → 1 ≤ c →
  8 * c ≤ Y.card → P.natDegree ≤ c → Q.natDegree ≤ c →
  (∀ x ∈ Y, P.eval (s x) ≠ 0 ∧ Q.eval (s x) ≠ 0 ∧
    w (P.eval (s x) / Q.eval (s x)) ≤ w (P.eval (f x) / Q.eval (f x) - P.eval (s x) / Q.eval (s x))) →
  ∃ a e : K, e ≠ 0 ∧ (Y.card : ℝ) ^ 2 * -Real.log (w (p : L)) ≤ 64 * c * (Y.card * (2 * M + 1) *
    (Y.filter fun x => ¬ place_ratio_pair w ![(s x - s a) / s e, 1] ![(f x - s a) / s e, 1] < 1).card * -Real.log (w (p : L)) +
      D / M * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (s x - s x'))|)

def no_good_approximation_exists : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L)
  (relation_data_fast_growing_bounds_algebraic O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ), ¬ S.conjugate_pair relation_data_fast_growing_bounds_algebraic O₁ O₂ ρ₁ ρ₂

def nontrivial_bilinear_vanishing {K L : Type} [Field K] [Field L] (s s' : K →+* L) (X : Finset K) (B : ℕ) : Prop :=
  ∃ a b c e : L, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧ ∃ X' ⊆ X, X.card ≤ X'.card + B ∧
    ∀ x ∈ X', a * s x * s' x + b * s x + c * s' x + e = 0

def bilinear_vanishing_from_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L) (relation_data_fast_growing_bounds_algebraic : L[X][X]),
  S.exact_normal_structure relation_data_fast_growing_bounds_algebraic → nontrivial_bilinear_vanishing S.s S.s' S.X (2 * S.P.m * S.P.N)

def polynomial_lifting_with_boundedness : Prop := ∀ (G : algebraic_closure_Q_ideal_saturation_main_theorems[X][X]) (V : Finset algebraic_closure_Q_ideal_saturation_main_theorems) (n : ℕ), ∃ Y : Finset algebraic_closure_Q_ideal_saturation_main_theorems,
  ∀ (L : Type) [Field L] (j : L →+* algebraic_closure_Q_ideal_saturation_main_theorems), (∀ y ∈ Y, y ∈ j.range) →
    ∃ H : L[X][X], H.map (mapRingHom j) = G ∧ ∀ v, j v ∈ V → iterated_splitting H n v

def monomial_key : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* algebraic_closure_Q_ideal_saturation_main_theorems) (P : sieve_parameter_conditions) (U : ℝ) (X : Finset K) (t : K → K),
  finrank ℚ K ^ 2 ≤ P.D → 1 ≤ U → section_data σ σ' P.p₀ (U / P.Q) →
  (∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : auxiliary_height_data L P (U * finrank ℚ L), A.tendsto_cubic_bound s X t) →
    nontrivial_bilinear_vanishing σ σ' X (2 * P.m * P.N)

structure master_hypotheses_bundle_main_implication_chains : Prop where
  p1 : poly_q
  p2 : poly_q → lie_adjoint_and_bilinear_forms
  two_pow_le_ack_three : gaussian_sum_period_domain
  gauss_to_place_weight : gaussian_sum_period_domain → place_weight_properties
  place_weight_sym : place_weight_symmetry
  term_suyput : poly_q → gaussian_sum_period_domain → place_cokernel_vanishes_on_number_field
  primrec2_const_second : almost_finite_zeros
  prime_bound : poly_q → ts_bounded_diophantine
  power_eight_le_two_pow : almost_finite_zeros → ts_bounded_diophantine → discriminant_log_bound_with_theta
  x1 : matrix_modular_reduction_p_adic
  C0prime_lower_bound : matrix_modular_reduction_p_adic → valuation_dependent_determinant
  n0_cubed_le_n : place_wise_height_bound
  delta_le_v0_times_2T : valuation_dependent_determinant → zeta_theta_valuation_subring
  galois_height_bound_chain : lie_adjoint_and_bilinear_forms → gaussian_sum_period_domain → place_wise_height_bound → zeta_theta_valuation_subring → box_properties → tensor_product_span → final_height_dichotomy
  box_properties_2 : box_properties
  box_to_fiber : box_properties → fiber_nonvanishing_and_roots
  box_to_grid_vanish : box_properties → grid_vanishing_and_interpolation
  box_implies_tensor_span : box_properties → tensor_product_span
  c1 : box_properties → spectrum_map_composition
  c2 : box_properties → fiber_nonvanishing_and_roots → spectrum_map_composition → galois_ring_of_integers
  matrix_divisibility_implies_subspace_preservation : box_properties → galois_ring_of_integers → ring_hom_commutes
  four_element_fin_vector : small_height_null_vector
  shifted_cl_index : box_properties → spectrum_map_composition → galois_ring_of_integers → small_height_null_vector → pigeonhole_height_bound_height_comparison_framework
  main_result_101 : box_properties → existence_of_good_step
  main_classification_result : box_properties → monomial_decomposition
  secondary_classification_result : box_properties → fiber_nonvanishing_and_roots → galois_ring_of_integers → mv_poly_subst_adjoin
  weight_bound_via_dp_holds : box_properties → fiber_nonvanishing_and_roots → weight_bound_via_dp
  s1 : gaussian_sum_period_domain → bounded_degree_and_height_condition
  s2 : gaussian_sum_period_domain → place_weight_properties → place_cokernel_vanishes_on_number_field → final_height_dichotomy → box_properties → grid_vanishing_and_interpolation → kth_power_subalgebra_galois_action
  main_theorem_chain_2_main_implication_chains : gaussian_sum_period_domain → place_weight_properties → final_height_dichotomy → box_properties → grid_vanishing_and_interpolation → sup_det_linear_independence
  main_theorem_chain_3_main_implication_chains : place_weight_properties → place_cokernel_vanishes_on_number_field → final_height_dichotomy → box_properties → galois_ring_of_integers → ring_hom_commutes → root_counting_bound
  dense_pair_existence_in_finite_set : dense_pair_existence
  hypotheses_implication_chain : place_wise_height_bound → zeta_theta_valuation_subring → dense_pair_existence → ring_hom_row_transfer
  e1 : box_properties → fiber_nonvanishing_and_roots → galois_ring_of_integers → pigeonhole_height_bound_height_comparison_framework → existence_of_good_step → monomial_decomposition → eval_fst_ring_hom
  e2 : box_properties → fiber_nonvanishing_and_roots → galois_ring_of_integers → monomial_decomposition → mv_poly_subst_adjoin → root_counting_bound → euclidean_plane
  eval_rename_sum_inr_eq_aeval_map : place_weight_properties → lie_adjugation_intertwining
  bounded_rational_projection_with_lifting_main_implication_chains : place_weight_properties → euclidean_plane → lie_adjugation_intertwining → weight_decomposition_proximity
  main_implication_chain_main_implication_chains_2 : box_properties → fiber_nonvanishing_and_roots → valuation_integrality_spectral
  nonzero_weight_existence_main_implication_chains_2 : galois_descent_iterated_bounds
  valuation_decrease_under_map_main_implication_chains_3 : valuation_decrease_under_map_main_implication_chains_2
  relation_counting_bound_main_implication_chains_3 : relation_counting_bound_main_implication_chains_2
  poly_q_implies_log_height_inequality : poly_q → log_height_inequality_main_implication_chains
  sum_log_place_bound_main_implication_chains_3 : sum_log_place_bound_main_implication_chains_2
  valuation_and_height_implication_chain : gaussian_sum_period_domain → valuation_decrease_under_map_main_implication_chains_2 → relation_counting_bound_main_implication_chains_2 → log_height_inequality_main_implication_chains → ratio_approximation_bound_main_implication_chains
  opaque_ten_hypothesis_implication_chain : poly_q → place_weight_properties → weight_bound_via_dp → bounded_degree_and_height_condition → sup_det_linear_independence → weight_decomposition_proximity → valuation_integrality_spectral → galois_descent_iterated_bounds → sum_log_place_bound_main_implication_chains_2 → ratio_approximation_bound_main_implication_chains → no_good_approximation_exists
  bilinear_vanishing_main_implication : place_weight_symmetry → box_properties → monomial_decomposition → eval_fst_ring_hom → no_good_approximation_exists → bilinear_vanishing_from_condition
  base_flat_property_holds : polynomial_lifting_with_boundedness
  key : box_properties → bounded_degree_and_height_condition → kth_power_subalgebra_galois_action → bilinear_vanishing_from_condition → polynomial_lifting_with_boundedness → monomial_key

theorem master_hypotheses_bundle_main_implication_chains.master_hypotheses_conclusion (h : master_hypotheses_bundle_main_implication_chains) : discriminant_log_bound_with_theta ∧ ring_hom_row_transfer ∧ monomial_key := by
  have p2 := h.p2 h.p1
  have gauss_to_place_weight := h.gauss_to_place_weight h.two_pow_le_ack_three
  have term_suyput := h.term_suyput h.p1 h.two_pow_le_ack_three
  have delta_le_v0_times_2T := h.delta_le_v0_times_2T (h.C0prime_lower_bound h.x1)
  have b := h.box_to_fiber h.box_properties_2
  have c := h.box_to_grid_vanish h.box_properties_2
  have galois_height_bound_chain := h.galois_height_bound_chain p2 h.two_pow_le_ack_three h.n0_cubed_le_n delta_le_v0_times_2T h.box_properties_2 (h.box_implies_tensor_span h.box_properties_2)
  have c1 := h.c1 h.box_properties_2
  have c2 := h.c2 h.box_properties_2 b c1
  have main_classification_result := h.main_classification_result h.box_properties_2
  have s1 := h.s1 h.two_pow_le_ack_three
  have main_theorem_chain_3_main_implication_chains := h.main_theorem_chain_3_main_implication_chains gauss_to_place_weight term_suyput galois_height_bound_chain h.box_properties_2 c2 (h.matrix_divisibility_implies_subspace_preservation h.box_properties_2 c2)
  have bounded_rational_projection_with_lifting_main_implication_chains := h.bounded_rational_projection_with_lifting_main_implication_chains gauss_to_place_weight (h.e2 h.box_properties_2 b c2 main_classification_result (h.secondary_classification_result h.box_properties_2 b c2) main_theorem_chain_3_main_implication_chains) (h.eval_rename_sum_inr_eq_aeval_map gauss_to_place_weight)
  have opaque_ten_hypothesis_implication_chain := h.opaque_ten_hypothesis_implication_chain h.p1 gauss_to_place_weight (h.weight_bound_via_dp_holds h.box_properties_2 b) s1 (h.main_theorem_chain_2_main_implication_chains h.two_pow_le_ack_three gauss_to_place_weight galois_height_bound_chain h.box_properties_2 c) bounded_rational_projection_with_lifting_main_implication_chains (h.main_implication_chain_main_implication_chains_2 h.box_properties_2 b) h.nonzero_weight_existence_main_implication_chains_2 h.sum_log_place_bound_main_implication_chains_3
    (h.valuation_and_height_implication_chain h.two_pow_le_ack_three h.valuation_decrease_under_map_main_implication_chains_3 h.relation_counting_bound_main_implication_chains_3 (h.poly_q_implies_log_height_inequality h.p1))
  have e1 := h.e1 h.box_properties_2 b c2 (h.shifted_cl_index h.box_properties_2 c1 c2 h.four_element_fin_vector) (h.main_result_101 h.box_properties_2) main_classification_result
  exact ⟨h.power_eight_le_two_pow h.primrec2_const_second (h.prime_bound h.p1), h.hypotheses_implication_chain h.n0_cubed_le_n delta_le_v0_times_2T h.dense_pair_existence_in_finite_set,
    h.key h.box_properties_2 s1 (h.s2 h.two_pow_le_ack_three gauss_to_place_weight term_suyput galois_height_bound_chain h.box_properties_2 c) (h.bilinear_vanishing_main_implication h.place_weight_sym h.box_properties_2 main_classification_result e1 opaque_ten_hypothesis_implication_chain) h.base_flat_property_holds⟩

end height_comparison_framework.compatible_valuation_family_structure
