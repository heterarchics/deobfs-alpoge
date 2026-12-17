module

public import Proofs.bounded_step_function_props
public import Proofs.projection_orth_decomp
public import Proofs.lattice_step_functions
public import Proofs.pi_map_submodule_rank

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling
open normed_smul_metric_space

section Lattice
variable {L : Type*} [valued_complete_lattice L]

private theorem step_function_delta_bound (x : step_function_structure_entropy_decomposition_determinant L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.is_rat_trunc a ≤ (x.is_rat_trunc b).translate_step δ := by
  intro c
  simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs <;> first
    | exact le_top | exact bot_le | (exfalso; linarith) | exact x.anti (by linarith)

theorem step_lipschitz_in_parameter (hm : lift_sum_formula L = 1) (x : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ≥0) :
    dist (x.is_rat_trunc a) (x.is_rat_trunc b) ≤ |(a : ℝ) - b| := by
  have e : (b : ℝ) - a ≤ |(a : ℝ) - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have h := step_function_structure_entropy_decomposition_determinant.mutual_approx_bound (abs_nonneg _) (step_function_delta_bound x (le_abs_self _) e)
    (step_function_delta_bound x e (le_abs_self _))
  rwa [hm, Real.sqrt_one, mul_one] at h

theorem step_of_zero_is_zero (a : ℝ≥0) : (0 : step_function_structure_entropy_decomposition_determinant L).is_rat_trunc a = 0 :=
  (step_function_structure_entropy_decomposition_determinant.zero_orthogonal_pair_lattice_steps.mono a.coe_nonneg).norm_bound_idempotent

theorem dist_eq_abs_val (hm : lift_sum_formula L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : dist x x.is_rat_of = |x.step_mean| := by
  rw [dist_comm, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm, abs_neg]

theorem norm_bound_from_radius_asymptotic_bounds_and_scaling (hm : lift_sum_formula L = 1) {x : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (h : x.bounded_support_step r) (hr : 0 ≤ r) :
    |x.step_mean| ≤ r := by
  have h₁ := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm x 0
  rw [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, sub_zero] at h₁
  exact h₁.trans (h.ball_bounds hr hm.le)

private theorem step_shift_composition (x : step_function_structure_entropy_decomposition_determinant L) (θ a : ℝ) :
    ((x.quantize_step 1 θ one_pos).translate_step (-θ)).step a = x.step (θ + ⌈a⌉) := by
  simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right, div_one,
    one_mul]

end Lattice

section admissible_sequence_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {ρ : ℕ}

theorem step_preserves_bounded (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (n : ℕ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y.is_rat_trunc n) n := by
  refine matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integer_step_implies_bounded (fun a => ?_) (by simpa using step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps y n)
  have key : ∀ k : ℤ, a ≤ k ↔ (⌈a⌉ : ℝ) ≤ k := fun k => by rw [Int.cast_le, Int.ceil_le]
  have k₁ := key (-n)
  have k₂ := key n
  push_cast at k₁ k₂
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast, k₁, k₂, h.1 a]

theorem norm_bound_idempotent (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : y.is_rat_trunc ρ = y :=
  step_function_structure_entropy_decomposition_determinant.bounded_support_step.norm_bound_idempotent (by rw [NNReal.coe_natCast]; exact h.scaled_component_has)

theorem step_bounded_by_ceil_plus_one {r : ℝ} (h : y.bounded_support_step r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((y.quantize_step 1 θ one_pos).translate_step (-θ)) (⌈r⌉₊ + 1) := by
  have cN : ∀ n : ℕ, ⌈-(n : ℝ)⌉ = -(n : ℤ) ∧ ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := fun n =>
    ⟨by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith,
      by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith⟩
  have hr := Nat.le_ceil r
  obtain ⟨h₀, h₁⟩ := hθ
  refine ⟨fun a => by rw [step_shift_composition, step_shift_composition, Int.ceil_intCast], ?_, ?_⟩
  · rw [step_shift_composition, (cN _).1]
    exact h.low _ (by push_cast; linarith)
  · rw [step_shift_composition, (cN _).2]
    exact h.high _ (by push_cast; linarith)

theorem group_action_preserves_bounded {A : admissible_structure_entropy_decomposition_determinant K} {y : A.M.F} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.map_submodule_by_linear g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h.1 a]
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h.2.1]; simp
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h.2.2]; simp
end admissible_sequence_structure

section measure_minkowski_constructions
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {y z : A.M.F}

theorem sub_unit_trivial (A : matroid_structure_entropy_decomposition_determinant_3) : lift_sum_formula (A.M.Sub Unit) = 1 := A.mass

theorem d_invariant_under (y : A.M.F) (c : ℝ) : d.D (y.translate_step c) = d.D y := by
  unfold entropy_structure.D
  exact congrArg Neg.neg (integral_sub_right_eq_self (fun b => d.deg (y.step b)) c)

theorem scaling_approximation_existence (successor_x : A.finite_step_range_condition y) (t : ℝ≥0) : ∃ y', A.finite_step_range_condition y' ∧ d.D y' ≤ t * d.D y ∧
    dist y' (t • y) ≤ 2 ∧ ∀ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_depth_n_exact_extension (successor_x.smul t) one_pos
  refine ⟨_, ((successor_x.smul t).quantize_step θ one_pos).translate_step (-θ), ?_, ?_,
    fun ρ h => step_bounded_by_ceil_plus_one (h.scaled_component_has.smul t) hθ⟩
  · rw [d_invariant_under, ← d.D_smul_eq t 0 y, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]; exact hD
  refine (step_function_structure_entropy_decomposition_determinant.mutual_approx_bound (by norm_num : (0 : ℝ) ≤ 2) (fun a => ?_) fun a => ?_).trans
    (by simp [sub_unit_trivial A])
  · rw [step_shift_composition, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]; exact step_function_structure_entropy_decomposition_determinant.anti _ (by linarith [Int.le_ceil a, hθ.1])
  · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_shift_composition]
    exact step_function_structure_entropy_decomposition_determinant.anti _ (by linarith [Int.ceil_lt_add_one (a - 2), hθ.2])

theorem approximation_existence_step_refinement_convolution_3 {ρ : ℕ} (successor_x : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (a : ℝ≥0) :
    ∃ y', A.finite_step_range_condition y' ∧ d.D y' ≤ d.D y ∧ dist y' (y.is_rat_trunc a).is_rat_of ≤ 2 ∧
      matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := sub_unit_trivial A
  set n := ⌊(a : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hN : 2 * (a : ℝ) ≤ ⌈2 * (a : ℝ)⌉₊ := Nat.le_ceil _
  have hc := step_preserves_bounded hy n
  obtain ⟨m₁, m₂⟩ := abs_le.1 (norm_bound_from_radius_asymptotic_bounds_and_scaling hm hc.scaled_component_has n.cast_nonneg)
  set k := ⌊(y.is_rat_trunc n).step_mean⌋
  have hk₁ := Int.floor_le (y.is_rat_trunc n).step_mean
  have hk₂ := Int.lt_floor_add_one (y.is_rat_trunc n).step_mean
  have hk₃ : -(n : ℤ) ≤ k := Int.le_floor.2 (by push_cast; linarith)
  have hk₄ : -(n : ℝ) ≤ k := by exact_mod_cast hk₃
  refine ⟨(y.is_rat_trunc n).translate_step (-k), (successor_x.is_rat_trunc n).translate_step _, ?_, ?_, ?_⟩
  · rw [d_invariant_under]; exact d.distance_nonnegative_scaling_bound successor_x n
  · have h₁ : dist ((y.is_rat_trunc n).translate_step (-k)) (y.is_rat_trunc n).is_rat_of ≤ 1 := by
      rw [← step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant hm _ (-k), dist_eq_abs_val hm, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, hm, abs_le]
      constructor <;> linarith
    have h₂ := (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans (step_lipschitz_in_parameter hm y n a)
    rw [NNReal.coe_natCast, abs_sub_comm, abs_of_nonneg (by linarith)] at h₂
    linarith [dist_triangle ((y.is_rat_trunc n).translate_step (-k)) (y.is_rat_trunc n).is_rat_of (y.is_rat_trunc a).is_rat_of,
      Nat.lt_floor_add_one (a : ℝ)]
  refine matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integer_step_implies_bounded (fun b => ?_) ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add]
  · rw [hc.1, hc.1 (_ + _), Int.ceil_add_intCast, ← Int.cast_add, Int.ceil_intCast]
  · exact hc.scaled_component_has.low _ (by linarith)
  · exact hc.scaled_component_has.high _ (by linarith)

theorem degree_addition_bound {C : ℝ} (hC : 0 ≤ C) (box : d.triangle_and_distance_bounds C) {r : ℕ} (hr : 1 ≤ r) (successor_x : A.finite_step_range_condition y)
    (frobenius_lift_degree_bound_result : A.finite_step_range_condition z) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y r) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hb := box y z 1 r one_pos (by exact_mod_cast hr) successor_x frobenius_lift_degree_bound_result (bounded_at_one_iff.2 hy)
    (bounded_at_one_iff.2 hz)
  have hs : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.vec_single_of_vanishing ℓ y z := tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 ℓ y z)
  have hl := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < 2 * r) : (0 : ℝ) < 2 * r)
  unfold entropy_structure.joint_deficiency at hb
  rw [div_one] at hb
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC r.cast_nonneg),
    mul_nonneg hC r.cast_nonneg]
end measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling
