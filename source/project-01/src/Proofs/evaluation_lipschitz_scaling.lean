module

public import Proofs.step_function_boundedness
public import Proofs.orthogonal_pair_projection
public import Proofs.step_function_structure
public import Proofs.pi_submodule_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling
open normed_smul_metric_space

section Lattice
variable {L : Type*} [valued_complete_lattice L]

private theorem distance_le_delta_bound (x : step_function_structure_entropy_decomposition_determinant L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.is_unit_dilation a ≤ (x.is_unit_dilation b).is_unit_translation δ := fun c => by
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem evaluation_lipschitz_bound_asymptotic_bounds_and_scaling (hm : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ≥0) : dist (x.is_unit_dilation a) (x.is_unit_dilation b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using step_function_structure_entropy_decomposition_determinant.dist_bound_via_shift (abs_nonneg _) (distance_le_delta_bound x h₁ h₂) (distance_le_delta_bound x h₂ h₁)

theorem evaluation_of_zero_is_zero (a : ℝ≥0) : (0 : step_function_structure_entropy_decomposition_determinant L).is_unit_dilation a = 0 := (step_function_structure_entropy_decomposition_determinant.zero_at_zero_orthogonal_pair_lattice_steps.mono a.coe_nonneg).scale_by_idempotent

theorem dist_self_eq_abs (hm : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : dist x x.shift_by_neg_mean = |x.step_mean| := by
  rw [dist_comm, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 hm, abs_neg]

theorem ball_bound_abs_coord (hm : top_val L = 1) {x : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (h : x.bounded_support_step r) (hr : 0 ≤ r) :
    |x.step_mean| ≤ r := by
  have := step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist hm x 0
  rw [step_function_structure_entropy_decomposition_determinant.mass_zero, sub_zero] at this
  exact this.trans (h.bounded_z_le_R hr hm.le)
end Lattice

section admissible_sequence_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {ρ : ℕ}

theorem scaling_preserves_membership_asymptotic_bounds_and_scaling (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (n : ℕ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y.is_unit_dilation n) n := by
  refine .step_constant_implies_bounded (fun a => ?_) (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast, low, high, ← h.1 a]

theorem scale_by_idempotent (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : y.is_unit_dilation ρ = y := step_function_structure_entropy_decomposition_determinant.bounded_support_step.scale_by_idempotent h.exists_bounded

theorem scaled_membership_ceil_bound {r : ℝ} (h : y.bounded_support_step r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((y.is_unit_modulation 1 θ one_pos).is_unit_translation (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.is_unit_modulation 1 θ one_pos).is_unit_translation (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem group_action_preserves_predicate {A : admissible_structure_entropy_decomposition_determinant K} {y : A.M.F} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.sigma_fst_is_type_fn g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_top_hom_submodule_lattice_action_2 _),
    (congrArg _ h.2.2).trans (matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_bot_hom_submodule_lattice_action_2 _)⟩
end admissible_sequence_structure

section measure_minkowski_constructions
variable {A : adelic_structure} (d : entropy_structure A) {y z : A.M.F}

theorem sub_unit_has_trivial_valuation (A : adelic_structure) : top_val (A.M.Sub Unit) = 1 := A.mass

theorem scaling_preserves_dimension (y : A.M.F) (c : ℝ) : d.D (y.is_unit_translation c) = d.D y := by
  simpa using d.D_smul_scaling 1 c y

theorem kernel_eq_image_pi_smul (fin_rank_congruence : A.finite_step_range_condition y) (t : ℝ≥0) : ∃ y', A.finite_step_range_condition y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.extend_metric_to_depth_n (fin_rank_congruence.smul t) one_pos
  refine ⟨((t • y).is_unit_modulation 1 θ one_pos).is_unit_translation (-θ), ((fin_rank_congruence.smul t).is_unit_modulation θ one_pos).is_unit_translation _, ?_, ?_,
    fun ρ h => scaled_membership_ceil_bound (h.exists_bounded.smul t) hθ⟩
  · rw [scaling_preserves_dimension, ← d.D_smul_scaling t 0 y, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
    exact hD
  · have shift := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 (sub_unit_has_trivial_valuation A) ((t • y).is_unit_modulation 1 θ one_pos) (-θ)
    have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := θ) one_pos (t • y)
    rw [sub_unit_has_trivial_valuation, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).is_unit_modulation 1 θ one_pos).is_unit_translation (-θ)) ((t • y).is_unit_modulation 1 θ one_pos) (t • y), hθ.2]

theorem approximate_scaled_projection {ρ : ℕ} (fin_rank_congruence : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (a : ℝ≥0) : ∃ y', A.finite_step_range_condition y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.is_unit_dilation a).shift_by_neg_mean ≤ 2 ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := sub_unit_has_trivial_valuation A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.is_unit_dilation n).step_mean
  have mean : |m| ≤ n := ball_bound_abs_coord hm (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ), (fin_rank_congruence.is_unit_dilation n).is_unit_translation _, ?_, ?_,
    ((scaling_preserves_membership_asymptotic_bounds_and_scaling hy n).is_unit_translation _).Le_antitone ?_⟩
  · rw [scaling_preserves_dimension]
    exact d.distance_nonnegative_scaling_bound fin_rank_congruence n
  · have shift : dist ((y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ)) (y.is_unit_dilation n).shift_by_neg_mean ≤ 1 := by
      have e : (y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ) = (y.is_unit_dilation n).shift_by_neg_mean.is_unit_translation (⌈-m⌉ + m) := by
        rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps]; congr 1; ring
      rw [e, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.is_unit_dilation n).shift_by_neg_mean (y.is_unit_dilation a).shift_by_neg_mean ≤ 1 := by
      refine (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans ((evaluation_lipschitz_bound_asymptotic_bounds_and_scaling hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ)) (y.is_unit_dilation n).shift_by_neg_mean (y.is_unit_dilation a).shift_by_neg_mean]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem dimension_sum_bound {C : ℝ} (hC : 0 ≤ C) (box : d.triangle_and_distance_bounds C) {r : ℕ} (hr : 1 ≤ r) (fin_rank_congruence : A.finite_step_range_condition y) (weighted_homogeneous_sum_height_bounds : A.finite_step_range_condition z)
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y r) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.defect_subadditivity_bound (adelic_structure.geometric_data.triv A) box one_pos hr' fin_rank_congruence weighted_homogeneous_sum_height_bounds (bounded_iff.2 hy) (bounded_iff.2 hz)
  simp only [d.trivial_defect_eq_D, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling
