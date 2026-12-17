module

public import Proofs.weighted_valuation_lipschitz
import Proofs.evaluation_lipschitz_scaling
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.monotone_map_step_bounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.approximation_height
open asymptotic_bounds_and_scaling
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {x x' : S.weighted_l1_ball} {y y' : ℕ → S.A.M.F}

theorem approximation_height_bound_approximation_height (h : S.homogeneous_eval_membership_relation y x) (fin : ∀ i, S.A.finite_step_range_condition (y' i)) {ρ : ℕ → ℕ} (approximation_step_frobenius_approximation_convergence : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (of_target : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.homogeneous_eval_membership_relation y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).step_mean - (y' i).step_mean) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist (sub_unit_has_trivial_valuation S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (f_is_small_o_lam S of_target))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, eventually_pos_lambda_times_J S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.depth_nonnegative (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.ext_is_good y' := ⟨fin, ⟨ρ, approximation_step_frobenius_approximation_convergence, hρ⟩, mean, bound⟩
  exact ⟨h.approximable_implies_cauchy adm of_target,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (ramification_data_hahn_series_order_ramification.ext_is_good.ht_well_defined_and_nonneg adm).1 (height ε hε)⟩

theorem approximation_uniqueness_approximation_height (h : S.homogeneous_eval_membership_relation y x) (h' : S.homogeneous_eval_membership_relation y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.distance_tendsto h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem tendsto_distance_truncation (h : S.homogeneous_eval_membership_relation y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.specialized_witness_weighted_valuation_3 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).is_unit_dilation (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, approximation_step_frobenius_approximation_convergence⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [approximation_step_frobenius_approximation_convergence, range, (h.distance_tendsto rep).eventually_lt_const close] with i hb hn hi
  have tail := step_function_structure_entropy_decomposition_determinant.dist_to_truncation_bound_orthogonal_pair_lattice_steps_2 (x := y i) (R := n i) (hb.weight_dominate hn).exists_bounded
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem existence_bounded_height_approximant (h : S.homogeneous_eval_membership_relation y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.specialized_witness_weighted_valuation_3 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.homogeneous_eval_membership_relation y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (n i) := by
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, -⟩ := h.1.range
  have extend_indexed_option := fun i => scaling_preserves_membership_asymptotic_bounds_and_scaling (approximation_step_frobenius_approximation_convergence i) (n i)
  have main := approximation_height_bound_approximation_height h (fun i => (h.1.fin i).is_unit_dilation (n i)) extend_indexed_option hn (tendsto_distance_truncation h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(ramification_data_hahn_series_order_ramification.ext_is_good.ht_well_defined_and_nonneg h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), eventually_pos_lambda_times_J S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.distance_nonnegative_scaling_bound (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, extend_indexed_option⟩

variable (S) in
theorem lam_squared_big_o :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lam_bound_exp, j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem existence_approximant_with_lambda_squared (hx : x ∈ S.admissible_growth) (h : S.homogeneous_eval_membership_relation y x) :
    ∃ y', S.homogeneous_eval_membership_relation y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (S.lam i ^ 2) := by
  refine existence_bounded_height_approximant h (lam_squared_big_o S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((lam_tendsto_at_top_asymptotic_bounds_and_scaling S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem density_height_bound (h : S.homogeneous_eval_membership_relation y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.admissible_growth, ∃ y', S.homogeneous_eval_membership_relation y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.homogeneous_eval_membership_relation y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.finite_step_range_condition (w i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', chain_from_atTop_convergence, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, aeval_support_subset_expansion, le, approximation_step_frobenius_approximation_convergence⟩ := existence_approximant_with_lambda_squared chain_from_atTop_convergence rep
    exact ⟨w, fun i => ⟨aeval_support_subset_expansion.1.fin i, approximation_step_frobenius_approximation_convergence i⟩, ((h.distance_tendsto aeval_support_subset_expansion).eventually_lt_const close).and
      ((ramification_data_hahn_series_order_ramification.ext_is_good.ht_well_defined_and_nonneg aeval_support_subset_expansion.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := height_equality_existence R.U R.hU _ small
  have chi_norm_sq_vanishes : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, approximation_height_bound_approximation_height h (fun i => (good _ i).1) (fun i => (good _ i).2) (lam_squared_big_o S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) chi_norm_sq_vanishes)
    fun ε hε => ?_⟩
  filter_upwards [diag, chi_norm_sq_vanishes.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem truncation_lipschitz_approximation_height (a : ℝ≥0) : LipschitzWith 1 (S.limit_2 a) :=
  (ultraproduct_metric_quotient.exists_map_indexed _ 1 (S.clamp_operator_lipschitz a) (S.evaluation_of_zero_is_zero a)).choose_spec.1

theorem eventually_fixed_implies_stabilizer_eq_id {a : ℝ≥0} (h : S.homogeneous_eval_membership_relation y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).is_unit_dilation (a * S.lam i) = y i) : S.limit_2 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.is_unit_dilation a
  refine approximation_uniqueness_approximation_height rep (h.approximable_implies_cauchy rep.1 ?_)
  have bound := h.tendsto_evaluation_at_limit.2.2.add (bounded_seq_div_lambda_tendsto_zero S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).shift_by_neg_mean).trans (by linarith)) (Nat.cast_nonneg _)

theorem stabilizer_monotone_large_scale {a a' : ℝ≥0} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (ha : a + 1 ≤ a') : S.limit_2 a' x = x := by
  obtain ⟨y, rep, approximation_step_frobenius_approximation_convergence⟩ := h
  refine eventually_fixed_implies_stabilizer_eq_id rep ?_
  filter_upwards [approximation_step_frobenius_approximation_convergence, lam_ge_one_parameter_bounds_inequalities S] with i hi h₁
  refine step_function_structure_entropy_decomposition_determinant.bounded_support_step.scale_by_idempotent (hi.exists_bounded.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.approximation_height
