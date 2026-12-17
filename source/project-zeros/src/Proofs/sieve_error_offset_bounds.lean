module

public import Proofs.height_function_structure
public import Proofs.diophantine_approx_support
public import Proofs.power_of_two_log_bound
public import Proofs.submodule_measure_validity
public import Proofs.parallelogram_law_distance
public import Proofs.valuation_lipschitz_support
public import Proofs.module_cover_distance
public import Proofs.step_function_norm_bounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace sieve_error_offset_bounds

variable {h : masking_structure L} {c : ext_group_action_structure h.toExt}

theorem h_nonneg_sieve_error_offset_bounds (p : place_type_measure_minkowski_constructions L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem nonneg_depth_threshold_counting_4 (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) : 0 ≤ average_gap S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (h_nonneg_sieve_error_offset_bounds p) (S p).approximation_bound_nonneg

theorem off_lipschitz {p : place_type_measure_minkowski_constructions L} (T : dense_embedding_data h c p) (y z : h.W.M.F) : T.off y - T.off z ≤ dist y z * T.len := by
  rw [T.offset_factors_through_projection y, T.offset_factors_through_projection z]
  have e := T.offset_lipschitz_on_vanishing_subspace y.is_rat_of z.is_rat_of (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_measure_validity.sub_unit_trivial h.toExt) y)
    (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_measure_validity.sub_unit_trivial h.toExt) z)
  have d := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (submodule_measure_validity.sub_unit_trivial h.toExt) y z
  have := (abs_le.1 e).2
  nlinarith [T.approximation_bound_nonneg]

theorem off_bound_by_weight {p : place_type_measure_minkowski_constructions L} (T : dense_embedding_data h c p) (y : h.W.M.F) : T.off y ≤ norm_from_origin y * T.len := by
  have := off_lipschitz T y 0
  rw [T.offset_at_zero] at this
  simpa [norm_from_origin] using this

theorem sum_off_bound (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) (y : h.W.M.F) :
    ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (S p).off y ≤ norm_from_origin y * average_gap S s := by
  rw [average_gap, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := off_bound_by_weight (S p) y
  nlinarith [h_nonneg_sieve_error_offset_bounds (h := h) p]

theorem lower_bound_sieve_error_offset_bounds (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) {y : h.W.M.F} (hy : h.finite_step_range_condition y) :
    -(norm_from_origin y * average_gap S s) ≤ lattice_reindexing_linear_maps S s y := by
  have h0 := submodule_measure_validity.functional_nonneg h.toExt hy
  have := sum_off_bound S s y
  rw [lattice_reindexing_linear_maps]; linarith

theorem lipschitz_sieve_error_offset_bounds (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) (y w : h.W.M.F) :
    lattice_reindexing_linear_maps S s w - lattice_reindexing_linear_maps S s y ≤ h.rat_integral_def w - h.rat_integral_def y + dist y w * average_gap S s := by
  have : ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (S p).off y - ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (S p).off w ≤ dist y w * average_gap S s := by
    rw [← Finset.sum_sub_distrib, average_gap, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := off_lipschitz (S p) y w
    nlinarith [h_nonneg_sieve_error_offset_bounds (h := h) p]
  rw [lattice_reindexing_linear_maps, lattice_reindexing_linear_maps]; linarith

theorem upper_bound_sieve_error_offset_bounds (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) {y : h.W.M.F} (hy : y.step_mean = 0) :
    lattice_reindexing_linear_maps S s y ≤ h.rat_integral_def y + norm_from_origin (proj_onto_set y) * average_gap S s := by
  have : -(norm_from_origin (proj_onto_set y) * average_gap S s) ≤ ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (S p).off y := by
    rw [average_gap, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (S p).offset_lower_bound y hy
    nlinarith [h_nonneg_sieve_error_offset_bounds (h := h) p]
  rw [lattice_reindexing_linear_maps]; linarith

end sieve_error_offset_bounds

namespace sieve_error_offset_bounds

variable {h : masking_structure L} {c : ext_group_action_structure h.toExt}

theorem nonneg_sieve_error_offset_bounds_3 (x : h.W.M.F) : 0 ≤ norm_from_origin x := dist_nonneg

theorem iterate {supported_by_K_only : ℝ} (hB : h.joint_deficiency_lower_bound supported_by_K_only) (supported_by_k_3 : 0 ≤ supported_by_K_only) (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L))
    {w : h.W.M.F} {I : Finset pair_index_type_entropy_decomposition_determinant} {δ r Λ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (h_norm_nonzero : 0 ≤ Λ)
    (hw : h.finite_step_range_condition w) (hI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I w) (hM : step_function_is_staircase w δ r) (k : ℕ)
    (hk : ∀ j < k, Real.log (2 * (2 ^ j * r) / δ) ≤ Λ) :
    ∃ (m : h.W.M.F) (I' : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition m ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' m ∧ step_function_is_staircase m δ (2 ^ k * r) ∧
      lattice_reindexing_linear_maps S s m ≤ 2 ^ k * lattice_reindexing_linear_maps S s w + k * 2 ^ k * (supported_by_K_only * r * Λ) ∧
      norm_from_origin (proj_onto_set m) ≤ 2 ^ k * norm_from_origin (proj_onto_set w) ∧ norm_from_origin m ^ 2 ≤ 2 ^ k * norm_from_origin w ^ 2 + 4 ^ k * norm_from_origin (proj_onto_set w) ^ 2 := by
  induction k with
  | zero => exact ⟨w, I, hw, hI, by simpa using hM, by simp, by simp, by simp; positivity⟩
  | succ k ih =>
    obtain ⟨m, I', hm, hI', m_le_threshold, hs, hp, hn⟩ := ih fun j hj => hk j (by omega)
    have hr : 0 < r := lt_of_lt_of_le hδ hδr
    have two_pow_k_bound : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h_k_delta_bound_2 : δ ≤ 2 ^ k * r := le_trans hδr (le_mul_of_one_le_left hr.le two_pow_k_bound)
    obtain ⟨m', I'', hm', h_index_monotone, h_card_bound_13, hs', hp', hn'⟩ := approximation_log_bound.exists_approximation_with_log_bound hB S s hδ h_k_delta_bound_2 hm hI' m_le_threshold
    have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have bounded_rational_projection_from_linear_map : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have h_pow_le_16 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨m', I'', hm', h_index_monotone, ?_, ?_, ?_, ?_⟩
    · rw [e2]; convert h_card_bound_13 using 1; ring
    · have hl := hk k (lt_add_one k)
      have h0 : 0 ≤ supported_by_K_only * (2 ^ k * r) := by positivity
      have hX : supported_by_K_only * (2 ^ k * r) * Real.log (2 * (2 ^ k * r) / δ) ≤ 2 ^ k * (supported_by_K_only * r * Λ) := by
        have := mul_le_mul_of_nonneg_left hl h0
        linarith
      have h_log_height_nonneg_4 : 0 ≤ 2 ^ k * (supported_by_K_only * r * Λ) := by positivity
      rw [e2]; push_cast
      nlinarith
    · rw [e2]; nlinarith
    · have hq : norm_from_origin (proj_onto_set m) ^ 2 ≤ 4 ^ k * norm_from_origin (proj_onto_set w) ^ 2 := by
        have := pow_le_pow_left₀ (nonneg_sieve_error_offset_bounds_3 (proj_onto_set m)) hp 2
        rw [mul_pow, h_pow_le_16] at this
        exact this
      rw [e2, bounded_rational_projection_from_linear_map]; nlinarith

end sieve_error_offset_bounds

theorem sigma_height_lower_bound_uniform : ∃ C : ℝ, 0 < C ∧ ∀ (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ), entropy_admissibility h supported_by_K_only m0 →
    ∀ (c : ext_group_action_structure h.toExt) (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) (y : h.W.M.F) (R B : ℝ),
      h.IsRat y R B → 1 ≤ R → norm_from_origin (proj_onto_set y) * (1 + average_gap S s) ≤ 1 →
        -(C * supported_by_K_only * R * Real.log (2 * R * (1 + average_gap S s)) ^ 2) ≤ lattice_reindexing_linear_maps S s y ∧ lattice_reindexing_linear_maps S s y ≤ h.rat_integral_def y + 1 := by
  obtain ⟨C, hC, hnum⟩ := approximation_log_bound.power_of_two_log_bound
  refine ⟨C, hC, ?_⟩
  intro h supported_by_K_only m0 hL c S s y R B hy hR hpr
  have h_cast_nonneg_4 : 0 ≤ average_gap S s := sieve_error_offset_bounds.nonneg_depth_threshold_counting_4 S s
  have sieve_error_nonneg := sieve_error_offset_bounds.nonneg_sieve_error_offset_bounds_3 (h := h) (proj_onto_set y)
  have h_proj_coefficient : norm_from_origin (proj_onto_set y) * average_gap S s ≤ 1 := by nlinarith
  refine ⟨?_, by have := sieve_error_offset_bounds.upper_bound_sieve_error_offset_bounds S s hy.mean; linarith⟩
  set Θ := average_gap S s with hΘ
  have supported_by_k_3 : 100 ≤ supported_by_K_only := hL.hundred
  obtain ⟨ν, hN, hbound⟩ := hnum R Θ supported_by_K_only hR h_cast_nonneg_4 supported_by_k_3
  set δ : ℝ := 1 / (1 + Θ) with h_det_eq_6
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [h_det_eq_6, div_le_one (by linarith)]; linarith
  have delta_theta_bound : δ * Θ ≤ 1 := by
    rw [h_det_eq_6, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hy' : h.IsRat y R (h.rat_integral_def y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hw, h_bound_result_5, linear_map_diff, h_wd_eq, -⟩ := submodule_measure_validity.quantize_step hy' hδ (show R + 2 * δ ≤ 3 * R by linarith)
  obtain ⟨I, hI⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.module_cover_support_distance.exists_finite_support_decomposition h.toExt hw
  have radius_monotonicity : step_function_is_staircase w δ (3 * R) := metric_distance_parallelogram_law.radius_monotonicity_metric_distance_parallelogram_law h h_bound_result_5 le_rfl
  set Λ := Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) with h_lambda_def
  have h_norm_nonzero : 0 ≤ Λ := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 ^ (ν + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this (by linarith))
      (by linarith)
  have log_bound_41 : ∀ j < ν, Real.log (2 * (2 ^ j * (3 * R)) / δ) ≤ Λ := by
    intro j hj
    apply Real.log_le_log (by positivity)
    have e : 2 * (2 ^ j * (3 * R)) / δ = 2 ^ (j + 1) * (3 * R) * (1 + Θ) := by
      rw [h_det_eq_6]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ 3 * R * (1 + Θ) := by positivity
    nlinarith
  obtain ⟨m, -, hm, -, -, hs, -, hn⟩ :=
    sieve_error_offset_bounds.iterate hL.box (by linarith) S s hδ (by linarith) h_norm_nonzero hw hI radius_monotonicity ν log_bound_41
  have top_val_eq := submodule_measure_validity.sub_unit_trivial h.toExt
  have norm_sq_bound_6 : norm_from_origin w ≤ 3 * R := probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.bound_implies_norm_leq top_val_eq (by linarith) h_bound_result_5.2
  have h_nw_ne_zero := sieve_error_offset_bounds.nonneg_sieve_error_offset_bounds_3 (h := h) w
  have h_submodule_pow_le : norm_from_origin (proj_onto_set w) ≤ norm_from_origin (proj_onto_set y) + 2 * δ := by
    have := additive_combinatorics_sieve.Field.valuation_lipschitz_support_properties.norm_of_projection_le_dist h.toExt w y
    linarith
  have h_obtained_6 := sieve_error_offset_bounds.nonneg_sieve_error_offset_bounds_3 (h := h) (proj_onto_set w)
  have h_norm_times_theta : norm_from_origin (proj_onto_set w) * Θ ≤ 3 := by nlinarith
  set N : ℝ := 2 ^ ν with card_def_x
  have valuation_bound_submodule_2 : 0 < N := by positivity
  have bounded_rational_projection_from_linear_map : (4 : ℝ) ^ ν = N ^ 2 := by rw [card_def_x, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [bounded_rational_projection_from_linear_map] at hn
  set scaled_partial_sum_probabilistic_independence_bounds_3 := Real.sqrt N with scaled_sum
  have hsN : scaled_partial_sum_probabilistic_independence_bounds_3 ^ 2 = N := Real.sq_sqrt valuation_bound_submodule_2.le
  have h_sqrt_nonneg_11 : 0 ≤ scaled_partial_sum_probabilistic_independence_bounds_3 := Real.sqrt_nonneg N
  have hY : 3 * R * (1 + Θ) ≤ scaled_partial_sum_probabilistic_independence_bounds_3 := by
    have := Real.abs_le_sqrt hN
    rwa [abs_of_nonneg (by positivity)] at this
  have hnm : norm_from_origin m ≤ scaled_partial_sum_probabilistic_independence_bounds_3 * (3 * R) + N * norm_from_origin (proj_onto_set w) := by
    have hm0 := sieve_error_offset_bounds.nonneg_sieve_error_offset_bounds_3 (h := h) m
    have hsq : norm_from_origin m ^ 2 ≤ (scaled_partial_sum_probabilistic_independence_bounds_3 * (3 * R) + N * norm_from_origin (proj_onto_set w)) ^ 2 := by
      have : N * norm_from_origin w ^ 2 ≤ N * (3 * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ valuation_bound_submodule_2.le
        exact pow_le_pow_left₀ h_nw_ne_zero norm_sq_bound_6 2
      nlinarith [mul_nonneg (mul_nonneg h_sqrt_nonneg_11 (by linarith : (0 : ℝ) ≤ 3 * R)) (mul_nonneg valuation_bound_submodule_2.le h_obtained_6)]
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 hsq
  have h_m_le_theta : norm_from_origin m * Θ ≤ 4 * N := by
    have h1 : scaled_partial_sum_probabilistic_independence_bounds_3 * (3 * R) * Θ ≤ N := by
      have : 3 * R * Θ ≤ scaled_partial_sum_probabilistic_independence_bounds_3 := by nlinarith
      calc scaled_partial_sum_probabilistic_independence_bounds_3 * (3 * R) * Θ = scaled_partial_sum_probabilistic_independence_bounds_3 * (3 * R * Θ) := by ring
        _ ≤ scaled_partial_sum_probabilistic_independence_bounds_3 * scaled_partial_sum_probabilistic_independence_bounds_3 := mul_le_mul_of_nonneg_left this h_sqrt_nonneg_11
        _ = N := by rw [← hsN]; ring
    have h2 : N * norm_from_origin (proj_onto_set w) * Θ ≤ 3 * N := by
      have := mul_le_mul_of_nonneg_left h_norm_times_theta valuation_bound_submodule_2.le
      linarith
    have := mul_le_mul_of_nonneg_right hnm h_cast_nonneg_4
    linarith
  have ideal_restriction_norm_bound := sieve_error_offset_bounds.lower_bound_sieve_error_offset_bounds S s hm
  have h_lift_decomposition : 0 ≤ N * (lattice_reindexing_linear_maps S s w + 4 + ν * (supported_by_K_only * (3 * R) * Λ)) := by linarith
  have h_w_bound : -(4 + ν * (supported_by_K_only * (3 * R) * Λ)) ≤ lattice_reindexing_linear_maps S s w := by
    have := (mul_nonneg_iff_of_pos_left valuation_bound_submodule_2).1 h_lift_decomposition
    linarith
  have hyw : lattice_reindexing_linear_maps S s w - lattice_reindexing_linear_maps S s y ≤ 2 := by
    have := sieve_error_offset_bounds.lipschitz_sieve_error_offset_bounds S s y w
    have hd : dist y w * Θ ≤ 2 * δ * Θ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_right h_wd_eq h_cast_nonneg_4
    linarith
  linarith

end spectral_character_approximation.dense_embedding_data
