module

public import Proofs.diophantine_approximation_stability
public import Proofs.galois_field_decomposition
public import Proofs.index_restriction_decomposition
public import Proofs.height_bound_constants
public import Proofs.truncated_evaluation_rank
public import Proofs.approximation_error_transfer_2
public import Proofs.power_decay_existence
public import Proofs.diophantine_approximation_refinement
public import Proofs.spectral_approximation_bounds_2
public import Proofs.product_metric_distance
public import Proofs.approximation_existence
public import Proofs.quadratic_approximation_bounds
public import Proofs.orthogonality_outside_finset
public import Proofs.reduction_distance_bounds
public import Proofs.lipschitz_entropy_lower_bound
public import Proofs.projection_orth_decomp
public import Proofs.closeness_bound_constructions
public import Proofs.weight_subadditivity
public import Proofs.cardinality_automorphism_bounds
public import Proofs.operator_norm_and_concentration
public import Proofs.entropy_norm_bounds
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field height_bound_constants

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem diophantine_approximation_existence_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r₀ : ℕ) (v : weight_function_type L) (f : quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, f τ j ≤ m) → bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v) → (∀ τ j μ, E.weighted_step_function v τ j μ ≤ E.mk_word f τ j μ) →
      (∀ V, E.fiber_sum f V ≤ r₀) → E.closeness_condition m r₀ (E.Z ^ k)⁻¹ (E.weighted_step_function v) := by
  intro k
  obtain ⟨k₁, c₁, hA⟩ := approximation_error_transfer_diophantine_approximation_main_10 (L := L) k
  obtain ⟨c₂, hS⟩ := approximation_existence_and_bounds.approximation_by_averaged_evaluations hH (k₁ + 3)
  obtain ⟨k₄, c₄, hL⟩ := approximation_refinement_diophantine_approximation_main_10 (L := L) (k₁ + 3)
  obtain ⟨h_witness_20, hC⟩ := power_decay_existence hH k₄
  obtain ⟨c₆, normalized_cross_term⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  refine ⟨c₁ + c₂ + c₄ + h_witness_20 + c₆, fun E hE m r₀ v f hm1 witt_map_eq hmn hr hf boolean_component_weight hvf height_one_spectrum_of_maximal => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have h_last_result : E.Z ^ 3 / 4 ≤ E.Z ^ 3 := by have := pow_pos h_z_nonneg 3; linarith
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ V, E.closeness_condition m r₀ (E.Z ^ (k₁ + 3))⁻¹ (E.weighted_step_function (E.fiber_restriction v V)) := by
    intro V
    have preservation : ∀ τ j, approximation_existence_and_bounds.single_index_restrict E f V τ j ≤ m := fun τ j => (truncated_sum_le_full_value E f {V} τ j).trans (hf τ j)
    have hc0 : ∀ τ j, E.alg_closure_zmod_p_unitary_approximation_setup ≤ j → approximation_existence_and_bounds.single_index_restrict E f V τ j = 0 := fun τ j hj => truncated_sum_vanishes_beyond_bound E f {V} τ hj
    have h_sum_bound_15 : (E.total_index_sum (approximation_existence_and_bounds.single_index_restrict E f V) : ℝ) ≤ E.Z ^ 3 :=
      (approximation_existence_and_bounds.aggregate_bound_cubic E witt_map_eq preservation).trans h_last_result
    have hch := hC E (hE.mono (by omega)) m _ _ hm1 witt_map_eq hmn h_sum_bound_15 (approximation_existence_and_bounds.bounded_vanishing_implies_approximation E preservation hc0)
    have hr' : E.closeness_condition m r₀ (E.Z ^ k₄)⁻¹ (E.mk_word (approximation_existence_and_bounds.single_index_restrict E f V)) :=
      hch.mono le_rfl (by rw [approximation_existence_and_bounds.single_restrict_eq_single_component]; exact height_one_spectrum_of_maximal V) le_rfl
    have hon : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.fiber_restriction v V)) := by
      rw [← approximation_existence_and_bounds.single_restrict_eq_component]
      exact approximation_existence_and_bounds.smoothness_preserved_under_restriction E boolean_component_weight _
    have hle : ∀ τ j μ, E.weighted_step_function (E.fiber_restriction v V) τ j μ ≤ E.mk_word (approximation_existence_and_bounds.single_index_restrict E f V) τ j μ := by
      intro τ j μ
      rw [← approximation_existence_and_bounds.single_restrict_eq_component]
      exact approximation_existence_and_bounds.bound_preserved_under_restriction E hvf _ τ j μ
    exact hL E (hE.mono (by omega)) m r₀ _ _ hm1 witt_map_eq hmn hon (approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E preservation) hr hle hr'
  refine hA E (hE.mono (by omega)) m r₀ (E.weighted_step_function v) hm1 witt_map_eq hmn boolean_component_weight hr ?_
  intro h_domain X H x_times_h_ne_zero
  obtain ⟨hX, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (show uniform_random_variable (shifted_pair X H) from x_times_h_ne_zero)
  have hX' := approximation_existence_and_bounds.satisfies_crt_lift_independence_preservation E hr X H x_times_h_ne_zero
  have htf : (E.total_index_sum f : ℝ) ≤ E.Z ^ 3 := (approximation_existence_and_bounds.aggregate_bound_cubic E witt_map_eq hf).trans h_last_result
  have hSt := approximation_existence_and_bounds.monotone_top E htf h_domain.1
  have h_sieve_bound_4 := normalized_cross_term E (hE.mono (by omega)) m (E.total_index_sum f) E.top hm1 witt_map_eq hmn htf hSt
  have h1 := hS E (hE.mono (by omega)) m E.top v f X hm1 witt_map_eq hmn hf boolean_component_weight hvf h_sieve_bound_4 hSt hX
  have h2 := hS E (hE.mono (by omega)) m E.top v f (E.lift_top_mod_p_pow_r r₀ X H) hm1 witt_map_eq hmn hf boolean_component_weight hvf h_sieve_bound_4 hSt hX'
  have hres := approximation_existence_and_bounds.invariance_under_pairing E hr X H
  have h3 : dist (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top X)
      (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top (E.lift_top_mod_p_pow_r r₀ X H)) ≤
        E.product_of_G.card * (E.Z ^ (k₁ + 3))⁻¹ := by
    refine (spectral_character_approximation.product_metric_distance_bounds.product_metric_dist_bound_crt_reconstruction_and_entropy _ _ _).trans ?_
    calc ∑ V ∈ E.product_of_G, dist (E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top X)
          (E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top (E.lift_top_mod_p_pow_r r₀ X H))
        ≤ ∑ _V ∈ E.product_of_G, (E.Z ^ (k₁ + 3))⁻¹ := by
          refine Finset.sum_le_sum fun V _ => valuation_bound_estimate_discriminant_solution_decomposition V E.top E.top X (E.lift_top_mod_p_pow_r r₀ X H) h_domain h_domain hX hX' ?_
          rw [independent_family_measure.probability_of_false_event (fun o ho => ho (by rw [hres]))]
          have := E.sc.tau_positive_2
          positivity
      _ = E.product_of_G.card * (E.Z ^ (k₁ + 3))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := approximation_existence_and_bounds.card_bound_by_z_squared E
  have he : (E.Z ^ (k₁ + 3))⁻¹ = (E.Z ^ k₁)⁻¹ / E.Z ^ 3 := by
    rw [pow_add, mul_inv, div_eq_mul_inv]
  have hk : 0 < (E.Z ^ k₁)⁻¹ := by positivity
  have z_cubed_pos : 0 < E.Z ^ 3 := by positivity
  have hsum : (2 + (E.product_of_G.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ ≤ (E.Z ^ k₁)⁻¹ := by
    rw [he, ← mul_div_assoc, div_le_iff₀ z_cubed_pos]
    have hZ2 : 2 + (E.product_of_G.card : ℝ) ≤ E.Z ^ 3 := by nlinarith
    nlinarith
  calc dist (E.eval_S (E.weighted_step_function v) E.top X) (E.eval_S (E.weighted_step_function v) E.top (E.lift_top_mod_p_pow_r r₀ X H))
      ≤ dist (E.eval_S (E.weighted_step_function v) E.top X) (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top X) +
          dist (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top X)
            (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top (E.lift_top_mod_p_pow_r r₀ X H)) +
          dist (span_of_finset_pairwise E.product_of_G fun V => E.eval_S (E.weighted_step_function (E.fiber_restriction v V)) E.top (E.lift_top_mod_p_pow_r r₀ X H))
            (E.eval_S (E.weighted_step_function v) E.top (E.lift_top_mod_p_pow_r r₀ X H)) := dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k₁ + 3))⁻¹ + E.product_of_G.card * (E.Z ^ (k₁ + 3))⁻¹ + (E.Z ^ (k₁ + 3))⁻¹ := by
        rw [dist_comm _ (E.eval_S (E.weighted_step_function v) E.top (E.lift_top_mod_p_pow_r r₀ X H))]
        gcongr
    _ = (2 + (E.product_of_G.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ := by ring
    _ ≤ (E.Z ^ k₁)⁻¹ := hsum

theorem multi_dimensional_approximation_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₀ : ℕ) (f f' : quotient_valid_sections L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.distinct_indexed_pairs f f' →
      ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.fiber_sum f V ≤ r₀) → (∀ V, E.fiber_sum f' V ≤ r₀) →
      (∀ i, is_admissible_packing E.w E.sc m (q i)) → (∀ i, E.good_norm_condition m r₀ (q i)) → E.family_independence X →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := stability_under_perturbation (L := L) κ (k + κ + 4)
  obtain ⟨c₂, hR⟩ := diophantine_approximation_existence_diophantine_approximation_main_10 hH k₂
  obtain ⟨c₃, hO⟩ := main_inequality_decay hH κ (k + κ + 4)
  obtain ⟨c₄, h_inj_result⟩ := approximation_existence_and_bounds.lift_top_x (L := L)
  obtain ⟨h_witness_20, normalized_cross_term⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  obtain ⟨c₆, hN⟩ := existence_of_height_bound_constant_height_bound_constants (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆, fun E hE ι _ _ m r₀ f f' q _ X hι hm1 witt_map_eq hmn hf hf' hap h_sum_bound_15 height_one_spectrum_of_maximal hts'
    hadm depth_bound_hypothesis hX => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_weighted_bound_2 : ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_sum_bound_15
  set r₁ := min r₀ (E.total_index_sum f + E.total_index_sum f') with r_one_def
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_weighted_bound_2
  have h_height : ∀ i, E.good_norm_condition m r₁ (q i) := fun i => monotone_decreasing_height_bound_constants E (depth_bound_hypothesis i) (min_le_left _ _)
  have fiber_sum_bound : ∀ V, E.fiber_sum f V ≤ r₁ := fun V =>
    le_min (height_one_spectrum_of_maximal V) ((le_height_bound_constants E f V).trans (Nat.le_add_right _ _))
  have h_fiber_sum_2 : ∀ V, E.fiber_sum f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((le_height_bound_constants E f' V).trans (Nat.le_add_left _ _))
  have chi_exists : ∀ g : quotient_valid_sections L, (∀ τ j, g τ j ≤ m) → (∀ V, E.fiber_sum g V ≤ r₁) →
      E.closeness_condition m r₁ (E.Z ^ k₂)⁻¹ (E.mk_word g) := by
    intro g hg hgs
    have h := hR E (hE.mono (by omega)) m r₁ (indicator_threshold_def g) g hm1 witt_map_eq hmn hr₁ hg
      (by rw [indicator_eq_height_bound_constants]; exact approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg) (by rw [indicator_eq_height_bound_constants]; exact fun _ _ _ => le_rfl) hgs
    rwa [indicator_eq_height_bound_constants] at h
  obtain ⟨is_bounded_element_bounded_integer_matrix_constructions, hXs, h_sum_le_tower⟩ := h_inj_result E (hE.mono (by omega)) m r₁ q X hr₁ h_height hX
  have h_not_in_ideal_3 : ∀ i, uniform_random_variable (X i) := (indep_pi_iff.1 hX).1
  have h_proper_analytic_53 : ∀ i, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions i) := (indep_pi_iff.1 hXs).1
  have hY : ∀ i, E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := fun i => (depth_bound_hypothesis i).1.trans (bounded_by_top E (depth_bound_hypothesis i))
  have mu_ne_top : ∀ i : ι, E.good_norm_condition m r₁ E.top := fun i => approximation_existence_and_bounds.monotone_top E hr₁ (hY i)
  have h_monotone_top : ∀ i : ι, E.good_norm_condition m (E.total_index_sum f + E.total_index_sum f') E.top := fun i => approximation_existence_and_bounds.monotone_top E h_weighted_bound_2 (hY i)
  have vol_ne_top : ∀ i : ι, is_admissible_packing E.w E.sc m E.top := fun i =>
    normalized_cross_term E (hE.mono (by omega)) m r₁ E.top hm1 witt_map_eq hmn hr₁ (mu_ne_top i)
  have hpr : ∀ i, probability_x (fun o => E.lift_to_power r₁ (X i) o ≠ E.lift_to_power r₁ (is_bounded_element_bounded_integer_matrix_constructions i) o) ≤ E.sc.τ / 8 := by
    intro i
    have := E.sc.tau_positive_2
    refine le_trans (le_of_eq ?_) ((h_sum_le_tower i).trans (by linarith))
    exact independent_family_measure.probability_congr fun o => ne_comm
  have homogeneous_component_preserved_under_move : ∀ g : quotient_valid_sections L, (∀ τ j, g τ j ≤ m) → (∀ V, E.fiber_sum g V ≤ r₁) →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word g) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => E.mk_word g) (fun _ => E.top) is_bounded_element_bounded_integer_matrix_constructions)) ≤
        (E.Z ^ (k + κ + 4))⁻¹ := fun g hg hgs =>
    hM E (hE.mono (by omega)) m r₁ (fun _ => E.mk_word g) q (fun _ => E.top) X is_bounded_element_bounded_integer_matrix_constructions hι
      (fun i => ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg, hadm i⟩)
      (fun i => ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg, vol_ne_top i⟩) (fun _ => chi_exists g hg hgs) h_height mu_ne_top hX hXs hpr
  have moller_column_decomposition := homogeneous_component_preserved_under_move f hf fiber_sum_bound
  have modular_difference_expression_derivative := homogeneous_component_preserved_under_move f' hf' h_fiber_sum_2
  have ho := hO E (hE.mono (by omega)) m f f' (fun _ => E.top) is_bounded_element_bounded_integer_matrix_constructions hι hm1 witt_map_eq hmn hf hf' hap h_sum_bound_15 vol_ne_top h_monotone_top hXs
  have hn1 := hN E (hE.mono (by omega)) m (fun _ => E.mk_word f) q X
    (fun i => ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hf, hadm i⟩) h_not_in_ideal_3
  have hn2 := hN E (hE.mono (by omega)) m (fun _ => E.mk_word f') (fun _ => E.top) is_bounded_element_bounded_integer_matrix_constructions
    (fun i => ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hf', vol_ne_top i⟩) h_proper_analytic_53
  exact distance_approximation_transitivity E hι _ _ _ _ moller_column_decomposition modular_difference_expression_derivative hn1 hn2 ho

theorem matrix_constrained_approximation_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r₀ : ℕ) (f f' : quotient_valid_sections L) (a c : Option μ → bounded_measurable_function L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), G = 1 ∨ G = option_matrix μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.distinct_indexed_pairs f f' →
      ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.fiber_sum f V ≤ r₀) → (∀ V, E.fiber_sum f' V ≤ r₀) →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.mk_word f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.mk_word f' τ j μ') →
      (∀ i, E.good_norm_condition m r₀ (q i)) → (∀ i, E.good_norm_condition m r₀ (q' i)) → E.family_independence X → E.family_independence W →
      (∀ i, probability_x (fun ω => E.lift_to_power r₀ (W i) ω ≠ E.matrix_transformed_family G r₀ X i ω) ≤ E.sc.τ / 16) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := stability_under_perturbation (L := L) κ (k + κ + 4)
  obtain ⟨k₃, c₂, h_measure_bound_4⟩ := approximation_refinement_diophantine_approximation_main_10 (L := L) k₂
  obtain ⟨c₃, hR⟩ := diophantine_approximation_existence_diophantine_approximation_main_10 hH k₃
  obtain ⟨c₄, hO⟩ := closeness_bound_with_matrix hH κ (k + κ + 4)
  obtain ⟨h_witness_20, h_inj_result⟩ := approximation_existence_and_bounds.lift_top_x (L := L)
  obtain ⟨c₆, normalized_cross_term⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  obtain ⟨c7_nonneg, hN⟩ := existence_of_height_bound_constant_height_bound_constants (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆ + c7_nonneg, fun E hE μ _ _ m r₀ f f' a c G q q' _ _ X W hG hι hm1 witt_map_eq hmn hf hf'
    hap h_sum_bound_15 height_one_spectrum_of_maximal hts' hFa hFc hale hcle depth_bound_hypothesis h_left_kernel_5 hX hW hres => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_weighted_bound_2 : ((E.total_index_sum f + E.total_index_sum f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_sum_bound_15
  set r₁ := min r₀ (E.total_index_sum f + E.total_index_sum f') with r_one_def
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_weighted_bound_2
  have h_height : ∀ i, E.good_norm_condition m r₁ (q i) := fun i => monotone_decreasing_height_bound_constants E (depth_bound_hypothesis i) (min_le_left _ _)
  have aux_height_data : ∀ i, E.good_norm_condition m r₁ (q' i) := fun i => monotone_decreasing_height_bound_constants E (h_left_kernel_5 i) (min_le_left _ _)
  have fiber_sum_bound : ∀ V, E.fiber_sum f V ≤ r₁ := fun V =>
    le_min (height_one_spectrum_of_maximal V) ((le_height_bound_constants E f V).trans (Nat.le_add_right _ _))
  have h_fiber_sum_2 : ∀ V, E.fiber_sum f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((le_height_bound_constants E f' V).trans (Nat.le_add_left _ _))
  have chi_exists : ∀ g : quotient_valid_sections L, (∀ τ j, g τ j ≤ m) → (∀ V, E.fiber_sum g V ≤ r₁) →
      ∀ b : bounded_measurable_function L, bounded_measurable_function.is_pull_family E.g m b → (∀ τ j μ', b τ j μ' ≤ E.mk_word g τ j μ') → E.closeness_condition m r₁ (E.Z ^ k₂)⁻¹ b := by
    intro g hg hgs b hb hbg
    have h := hR E (hE.mono (by omega)) m r₁ (indicator_threshold_def g) g hm1 witt_map_eq hmn hr₁ hg
      (by rw [indicator_eq_height_bound_constants]; exact approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg) (by rw [indicator_eq_height_bound_constants]; exact fun _ _ _ => le_rfl) hgs
    rw [indicator_eq_height_bound_constants] at h
    exact h_measure_bound_4 E (hE.mono (by omega)) m r₁ b (E.mk_word g) hm1 witt_map_eq hmn hb (approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg) hr₁ hbg h
  obtain ⟨is_bounded_element_bounded_integer_matrix_constructions, hXs, h_sum_le_tower⟩ := h_inj_result E (hE.mono (by omega)) m r₁ q X hr₁ h_height hX
  obtain ⟨hWs, h_e0_snd⟩ := approximation_existence_and_bounds.matrix_linear_combination_preserves_structure E G is_bounded_element_bounded_integer_matrix_constructions hG hXs
  set graded_module_commutators : Option μ → product_finite_type → vec_mod_q E.w.D E.top := fun i ω => ∑ j, G i j • is_bounded_element_bounded_integer_matrix_constructions j ω with h_cartan_definite
  have h_not_in_ideal_3 : ∀ i, uniform_random_variable (X i) := (indep_pi_iff.1 hX).1
  have h_proper_analytic_41 : ∀ i, uniform_random_variable (graded_module_commutators i) := (indep_pi_iff.1 hWs).1
  have hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := (depth_bound_hypothesis none).1.trans (bounded_by_top E (depth_bound_hypothesis none))
  have mu_ne_top : E.good_norm_condition m r₁ E.top := approximation_existence_and_bounds.monotone_top E hr₁ hY
  have h_monotone_top : E.good_norm_condition m (E.total_index_sum f + E.total_index_sum f') E.top := approximation_existence_and_bounds.monotone_top E h_weighted_bound_2 hY
  have vol_ne_top : is_admissible_packing E.w E.sc m E.top := normalized_cross_term E (hE.mono (by omega)) m r₁ E.top hm1 witt_map_eq hmn hr₁ mu_ne_top
  have hτ := E.sc.tau_positive_2
  have h_crt_encoding : ∀ i, probability_x (fun o => E.lift_to_power r₁ (X i) o ≠ E.lift_to_power r₁ (is_bounded_element_bounded_integer_matrix_constructions i) o) ≤ E.sc.τ / 32 := fun i =>
    le_trans (le_of_eq (independent_family_measure.probability_congr fun o => ne_comm)) (h_sum_le_tower i)
  have h_lift_approx_bound_2 : ∀ i, probability_x (fun o => E.lift_to_power r₁ (W i) o ≠ E.lift_to_power r₁ (graded_module_commutators i) o) ≤ E.sc.τ / 8 := by
    intro i
    have ideal_restriction_norm_bound : probability_x (fun o => E.lift_to_power r₁ (W i) o ≠ E.matrix_transformed_family G r₁ X i o) ≤ E.sc.τ / 16 :=
      le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun o ho h' =>
        ho (matrix_linear_combination_truncation E G (r := r₀) (r' := r₁) (min_le_left _ _) (W i) X i o h')) (hres i)
    have h_matrix_def_2 : probability_x (fun o => E.matrix_transformed_family G r₁ X i o ≠ E.matrix_transformed_family G r₁ is_bounded_element_bounded_integer_matrix_constructions i o) ≤ E.sc.τ / 16 := by
      refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union (B := fun o => E.lift_to_power r₁ (X i) o ≠ E.lift_to_power r₁ (is_bounded_element_bounded_integer_matrix_constructions i) o)
        (C := fun o => E.lift_to_power r₁ (X none) o ≠ E.lift_to_power r₁ (is_bounded_element_bounded_integer_matrix_constructions none) o) fun o h1 h2 => ?_) ?_
      · push_neg at h1 h2
        refine not_not.2 (matrix_combination_congruence E G r₁ X is_bounded_element_bounded_integer_matrix_constructions i o fun j hj => ?_)
        rcases unique_nonzero_preimage hG i j hj with rfl | rfl
        · exact h1
        · exact h2
      · linarith [h_crt_encoding i, h_crt_encoding none]
    have hWr : ∀ o, E.lift_to_power r₁ (graded_module_commutators i) o = E.matrix_transformed_family G r₁ is_bounded_element_bounded_integer_matrix_constructions i o := fun o => by rw [h_e0_snd r₁ hr₁ i]
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union
      (B := fun o => E.lift_to_power r₁ (W i) o ≠ E.matrix_transformed_family G r₁ X i o)
      (C := fun o => E.matrix_transformed_family G r₁ X i o ≠ E.matrix_transformed_family G r₁ is_bounded_element_bounded_integer_matrix_constructions i o) fun o h1 h2 => ?_) ?_
    · push_neg at h1 h2
      push_neg
      rw [hWr o, h1, h2]
    · linarith
  have h_param_constraints_12 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) E.top := fun i => ⟨hm1, hmn, witt_map_eq, (hFa i).2.2.2.1, vol_ne_top⟩
  have h_param_constraint_3 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top := fun i => ⟨hm1, hmn, witt_map_eq, (hFc i).2.2.2.1, vol_ne_top⟩
  have moller_column_decomposition := hM E (hE.mono (by omega)) m r₁ a q (fun _ => E.top) X is_bounded_element_bounded_integer_matrix_constructions hι hFa h_param_constraints_12
    (fun i => chi_exists f hf fiber_sum_bound (a i) (hFa i).2.2.2.1 (hale i)) h_height (fun _ => mu_ne_top) hX hXs
    (fun i => le_trans (le_of_eq (independent_family_measure.probability_congr fun o => Iff.rfl)) ((h_crt_encoding i).trans (by linarith)))
  have modular_difference_expression_derivative := hM E (hE.mono (by omega)) m r₁ c q' (fun _ => E.top) W graded_module_commutators hι hFc h_param_constraint_3
    (fun i => chi_exists f' hf' h_fiber_sum_2 (c i) (hFc i).2.2.2.1 (hcle i)) aux_height_data (fun _ => mu_ne_top) hW hWs h_lift_approx_bound_2
  have ho := hO E (hE.mono (by omega)) m f f' a c G (fun _ => E.top) (fun _ => E.top) is_bounded_element_bounded_integer_matrix_constructions graded_module_commutators hG hι hm1 witt_map_eq hmn hf hf'
    hap h_sum_bound_15 h_param_constraints_12 h_param_constraint_3 hale hcle (fun _ => h_monotone_top) (fun _ => h_monotone_top) hXs hWs (fun i => by
      rw [independent_family_measure.probability_of_false_event fun o h' => h' (by rw [h_e0_snd _ h_weighted_bound_2 i])]
      positivity)
  have hn1 := hN E (hE.mono (by omega)) m a q X hFa h_not_in_ideal_3
  have hn2 := hN E (hE.mono (by omega)) m c (fun _ => E.top) graded_module_commutators h_param_constraint_3 h_proper_analytic_41
  exact distance_approximation_transitivity E hι _ _ _ _ moller_column_decomposition modular_difference_expression_derivative hn1 hn2 ho

theorem sum_lower_bound_approximation_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r₀ q : ℕ) [NeZero q] (v : weight_function_type L) (f : quotient_valid_sections L) (X : product_finite_type → vec_mod_q E.w.D q) (n : E.S.X), 1 ≤ m →
      (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 → (∀ τ j, f τ j ≤ m) → bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v) →
      (∀ τ j μ, E.weighted_step_function v τ j μ ≤ E.mk_word f τ j μ) → (∀ V, E.fiber_sum f V ≤ r₀) → is_admissible_packing E.w E.sc m q →
      E.good_norm_condition m r₀ q → uniform_random_variable X → E.S.lub_value n = 0 → dist n filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ 2 →
      ∑ V ∈ E.product_of_G, E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (E.fiber_restriction v V)) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function v) q X) n := by
  classical
  intro k
  obtain ⟨k', c₁, hG⟩ := approximation_existence_and_bounds.subadditivity_of_bilinear_form_approximation_existence_and_bounds (L := L) (k + 3)
  obtain ⟨c₂, hO⟩ := matrix_constrained_approximation_bound hH 0 k'
  refine ⟨c₁ + c₂ + k + 8, fun E hE m r₀ q _ v f X n hm1 witt_map_eq hmn hr hf boolean_component_weight hvf height_one_spectrum_of_maximal hadm depth_bound_hypothesis hX hn hdn => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have hcR : k + 8 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + k + 8 ≠ 0)) hE.2.1
  have hβ : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  set δ := E.g.β * (E.Z ^ (k + 3))⁻¹ with hδ
  have corollary_Q : E.S.b 0 n = 0 := by
    have h := E.S.pair_equiv_fin_mul.b_scales_linearly (0 : ℝ≥0) 0 (0 : E.w.W.M.F) n
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at h
    simpa using h
  have h_last_result : E.Z ^ 3 / 4 ≤ E.Z ^ 3 / 2 := by have := pow_pos h_z_nonneg 3; linarith
  have step : ∀ (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ A →
      E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (approximation_existence_and_bounds.restrict_triple_to_finset E v A)) q X) n +
          E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (E.fiber_restriction v V)) q X) n - 2 * δ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (approximation_existence_and_bounds.restrict_triple_to_finset E v (insert V A))) q X) n := by
    intro A V hV
    have h_pull_family_2 : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.fiber_restriction v V)) := by
      rw [← approximation_existence_and_bounds.single_restrict_eq_component]; exact approximation_existence_and_bounds.smoothness_preserved_under_restriction E boolean_component_weight _
    have h_step_bound_4 : ∀ τ j μ', E.weighted_step_function (E.fiber_restriction v V) τ j μ' ≤ E.mk_word (approximation_existence_and_bounds.single_index_restrict E f V) τ j μ' :=
      fun τ j μ' => by
        rw [← approximation_existence_and_bounds.single_restrict_eq_component]; exact approximation_existence_and_bounds.bound_preserved_under_restriction E hvf {V} τ j μ'
    have h_pull_family_6 : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (approximation_existence_and_bounds.restrict_triple_to_finset E v A) + E.weighted_step_function (E.fiber_restriction v V)) := by
      rw [← approximation_existence_and_bounds.sum_additivity_on_insert E v hV]; exact approximation_existence_and_bounds.smoothness_preserved_under_restriction E boolean_component_weight _
    rw [approximation_existence_and_bounds.sum_additivity_on_insert E v hV]
    set a := E.weighted_step_function (approximation_existence_and_bounds.restrict_triple_to_finset E v A)
    set b := E.weighted_step_function (E.fiber_restriction v V)
    have h_pull_family_3 : bounded_measurable_function.is_pull_family E.g m a := approximation_existence_and_bounds.smoothness_preserved_under_restriction E boolean_component_weight A
    have h_pull_family_4 : bounded_measurable_function.is_pull_family E.g m b := h_pull_family_2
    have hFa : E.parameter_size_constraints_complexity_degree_bounds m a q := ⟨hm1, hmn, witt_map_eq, h_pull_family_3, hadm⟩
    have h_norm_bound_9 : E.parameter_size_constraints_complexity_degree_bounds m b q := ⟨hm1, hmn, witt_map_eq, h_pull_family_4, hadm⟩
    have monomial_in_a : ∀ τ j, approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds E f A τ j ≤ m := fun τ j => (truncated_sum_le_full_value E f A τ j).trans (hf τ j)
    have h_support_subset_3 : ∀ τ j, approximation_existence_and_bounds.single_index_restrict E f V τ j ≤ m := fun τ j => (truncated_sum_le_full_value E f {V} τ j).trans (hf τ j)
    have htA := approximation_existence_and_bounds.aggregate_bound_cubic E witt_map_eq monomial_in_a
    have htV := approximation_existence_and_bounds.aggregate_bound_cubic E witt_map_eq h_support_subset_3
    have h_sum_bound_15 : ((E.total_index_sum (approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds E f A) + E.total_index_sum (approximation_existence_and_bounds.single_index_restrict E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      push_cast; linarith
    have h_fiber_sum_bound : ∀ W, E.fiber_sum (approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds E f A) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => truncated_sum_le_full_value E f A x.1 x.2) (height_one_spectrum_of_maximal W)
    have h_val_le_one : ∀ W, E.fiber_sum (approximation_existence_and_bounds.single_index_restrict E f V) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => truncated_sum_le_full_value E f {V} x.1 x.2) (height_one_spectrum_of_maximal W)
    have left_kernel_of_one_minus_eps : E.family_independence (fun _ : Option Empty => X) := by
      let e : vec_mod_q E.w.D q ≃ (Option Empty → vec_mod_q E.w.D q) :=
        { toFun := fun x _ => x, invFun := fun g => g none, left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by cases i with | none => rfl | some e => exact e.elim }
      exact independent_family_measure.indep_equiv_map hX e
    have hs : ∀ c : bounded_measurable_function L, E.product_construction_diophantine_approximation_main_10 (fun _ : Option Empty => c) (fun _ => q) (fun _ => X) = E.ℛ.sieve_map_definition c q X := by
      intro c
      simp [product_construction_diophantine_approximation_main_10, span_of_finset_pairwise]
    have h_weight_bound_8 := hO E (hE.mono (by omega)) (μ := Empty) m r₀ (approximation_existence_and_bounds.restrict_to_finset_approximation_existence_and_bounds E f A) (approximation_existence_and_bounds.single_index_restrict E f V)
      (fun _ => a) (fun _ => b) 1 (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp)
      hm1 witt_map_eq hmn monomial_in_a h_support_subset_3 (approximation_existence_and_bounds.disjoint_support_product E f f hV) h_sum_bound_15 h_fiber_sum_bound h_val_le_one (fun _ => hFa) (fun _ => h_norm_bound_9)
      (fun _ => approximation_existence_and_bounds.bound_preserved_under_restriction E hvf A)
      (fun _ => h_step_bound_4)
      (fun _ => depth_bound_hypothesis) (fun _ => depth_bound_hypothesis) left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps (fun i => by
        rw [independent_family_measure.probability_of_false_event fun ω h' => h' (matrix_combination_empty_index E r₀ X i ω).symm]
        have := E.sc.tau_positive_2
        positivity)
    rw [hs, hs] at h_weight_bound_8
    have cl_plus_aj_bound := hG E (hE.mono (by omega)) m q a b X n hFa h_norm_bound_9 hX
      (approximation_existence_and_bounds.orthogonality_outside_finset E m v hV) h_weight_bound_8 hn hdn
    have gamma_inv_in_a : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_pull_family_3⟩
    have h_not_mem_b0 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m b := ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_pull_family_4⟩
    have chain_tails_property_3 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a + b) := by
      exact ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_pull_family_6⟩
    have hd := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_additivity_bound E.ℛ (by omega) gamma_inv_in_a h_not_mem_b0 chain_tails_property_3 hadm hX
    have hlip := additive_combinatorics_sieve.modular_data_structure.b_lipschitz_in_y_modular_lift_approximations E.S.pair_equiv_fin_mul (E.ℛ.sieve_map_definition (a + b) q X)
      (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X) hn
    have h_val_ideal : dist (E.ℛ.sieve_map_definition (a + b) q X).is_rat_of (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X).is_rat_of ≤ E.sc.e * E.sc.T ^ 2 :=
      le_trans (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist E.S.pair_equiv_fin_mul.sub_unit_trivial _ _) hd
    have h_last_component_48 : dist n filtration_data_field_galois_approximation.o ≤ E.g.β * E.Z ^ 3 := by
      rw [hA] at hdn; calc dist n filtration_data_field_galois_approximation.o ≤ E.g.β * E.Z * E.Z ^ 2 := hdn
        _ = E.g.β * E.Z ^ 3 := by ring
    have h_j_bound_2 : E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ δ := error_term_bound_height_bound_constants E k hcR hZT
    have h_abs_le_lower_2 : |E.S.b (E.ℛ.sieve_map_definition (a + b) q X) n - E.S.b (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X) n| ≤
        dist (E.ℛ.sieve_map_definition (a + b) q X).is_rat_of (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X).is_rat_of * dist n filtration_data_field_galois_approximation.o := hlip
    have linear_le_tower : E.S.b (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X) n - δ ≤ E.S.b (E.ℛ.sieve_map_definition (a + b) q X) n := by
      have h1 := (abs_le.1 h_abs_le_lower_2).1
      have h2 : dist (E.ℛ.sieve_map_definition (a + b) q X).is_rat_of (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X).is_rat_of * dist n filtration_data_field_galois_approximation.o ≤ δ :=
        le_trans (mul_le_mul h_val_ideal h_last_component_48 dist_nonneg (mul_nonneg E.sc.chain_edge_lengths_positive.le (by positivity))) h_j_bound_2
      linarith
    linarith
  have key : ∀ A : Finset ((L ≃ₐ[ℚ] L) × ℕ),
      ∑ V ∈ A, E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (E.fiber_restriction v V)) q X) n - A.card * (2 * δ) ≤
        E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function (approximation_existence_and_bounds.restrict_triple_to_finset E v A)) q X) n := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : E.weighted_step_function (approximation_existence_and_bounds.restrict_triple_to_finset E v ∅) = 0 := by
        funext τ k μ
        simp [weighted_step_function, approximation_existence_and_bounds.restrict_triple_to_finset]
      rw [h0, E.ℛ.zero, corollary_Q]
      simp
    | insert V A hV ih =>
      rw [Finset.sum_insert hV, Finset.card_insert_of_notMem hV]
      have := step A V hV
      push_cast
      linarith
  have hk := key E.product_of_G
  rw [approximation_existence_and_bounds.sum_preserved_under_full_restrict] at hk
  have hfin : (E.product_of_G.card : ℝ) * (2 * δ) ≤ E.g.β * (E.Z ^ k)⁻¹ := cardinality_weighted_bound E k one_le_exp_beta
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
