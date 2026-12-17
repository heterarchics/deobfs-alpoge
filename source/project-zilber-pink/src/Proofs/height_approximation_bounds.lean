module
public import Proofs.weighted_valuation_lipschitz
import Proofs.step_function_lipschitz_2
import Proofs.asymptotic_big_o_bounds
import Proofs.lattice_step_truncation_bounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.approximation_height
open asymptotic_bounds_and_scaling
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' : S.weighted_l1_ball} {y y' : ℕ → S.A.M.F}

theorem height_bound_under_approximation (h : S.structure_lt_m y x) (fin : ∀ i, S.A.finite_step_range_condition (y' i)) {ρ : ℕ → ℕ} (scaled_ker_projection : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (Z_satisfies_relation : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.structure_lt_m y' x ∧ S.ht y' ≤ c := by
  have mean : (fun i => (y' i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound' (.of_forall fun i => ?_))
      (h.1.mean.abs_left.add (ratio_tendsto_zero_implies_little_o S Z_satisfies_relation))
    have h₁ := abs_sub_abs_le_abs_sub (y' i).step_mean (y i).step_mean
    have h₂ := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist (sub_unit_trivial S.A) (y i) (y' i)
    rw [abs_sub_comm] at h₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have tower_one_lower_bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, lam_sq_times_j_positive S] with i hi hs
    rw [Real.norm_of_nonneg (S.d.D_nonneg_witness_weighted_valuation (fin i)), Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).1 hi
  have adm : S.good_sequence_properties y' := ⟨fin, ⟨ρ, scaled_ker_projection, hρ⟩, mean, tower_one_lower_bound⟩
  exact ⟨h.bounded_of_approximable adm Z_satisfies_relation, le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg adm).1 (height ε hε)⟩

theorem relation_uniqueness_approximation_height (h : S.structure_lt_m y x) (h' : S.structure_lt_m y x') : x = x' := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  rfl

theorem tendsto_dist_to_ball (h : S.structure_lt_m y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.specialized_witness_weighted_valuation_3 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).is_rat_trunc (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (div_nonneg dist_nonneg (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨z, matrix_int_to_zmod, hz⟩, close, hn⟩ := approx (ε / 3) (by positivity)
  filter_upwards [(h.lift_distance_convergence matrix_int_to_zmod).eventually (gt_mem_nhds close), hz, hn] with i h₁ h₂ h₃
  have w : (z i).bounded_support_step ((n i : ℝ≥0) : ℝ) :=
    h₂.scaled_component_has.mono (by rw [NNReal.coe_natCast]; exact_mod_cast h₃)
  have two := step_function_structure_entropy_decomposition_determinant.dist_to_truncation_bound_orthogonal_pair_lattice_steps_3 (x := y i) w
  calc _ ≤ 2 * (dist (y i) (z i) / S.lam i) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right two (Nat.cast_nonneg _)
    _ < ε := by linarith

theorem existence_of_bounded_height_sequence_approximation_height (h : S.structure_lt_m y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.specialized_witness_weighted_valuation_3 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.structure_lt_m y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (n i) := by
  obtain ⟨ρ, scaled_ker_projection, -⟩ := h.1.range
  have fin := fun i => (h.1.fin i).is_rat_trunc (n i : ℝ≥0)
  have option_extension := fun i => step_preserves_bounded (scaled_ker_projection i) (n i)
  have low : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ),
      S.d.D ((y i).is_rat_trunc (n i)) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ S.ht y + ε := fun ε hε => by
    filter_upwards [(mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg (S := S) h.1).1.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε)), lam_sq_times_j_positive S] with i hi hs
    exact (div_le_div_of_nonneg_right (S.d.distance_nonnegative_scaling_bound (h.1.fin i) _) hs.le).trans hi
  obtain ⟨rep, le⟩ := height_bound_under_approximation h fin option_extension hn (tendsto_dist_to_ball h approx) low
  exact ⟨_, rep, le, option_extension⟩

variable (S) in
theorem lam_squared_big_O :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lambda_bounded_by_D, j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  have e : (R.J i ^ (1 / 20 : ℝ)) ^ 2 = R.J i ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, Nat.cast_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← e]
  gcongr

theorem existence_bounded_height_lam_squared (hx : x ∈ S.chain_and_tails_property) (h : S.structure_lt_m y x) :
    ∃ y', S.structure_lt_m y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (S.lam i ^ 2) := by
  obtain ⟨-, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := hx
  refine existence_of_bounded_height_sequence_approximation_height h (n := fun i => S.lam i ^ 2) (lam_squared_big_O S) fun ε hε => ?_
  obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  refine ⟨a, z, ha, close, ?_⟩
  filter_upwards [(lam_tendsto_atTop_asymptotic_bounds_and_scaling S).eventually_ge_atTop (a : ℝ)] with i hi
  refine Nat.ceil_le.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (S.lam i))]

private theorem decomposition_below_low {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P k i) :
    ∃ κ : ℕ → ℕ, ∀ K, ∀ᶠ i in (U : Filter ℕ), K ≤ κ i ∧ P (κ i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun K => ∀ j ≤ K, P j i) i, fun K => ?_⟩
  have all : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ {j | j ≤ K}, P j i :=
    (Set.finite_le_nat K).eventually_all.2 fun j _ => hP j
  filter_upwards [all, hU (eventually_ge_atTop K)] with i hi mem_range_fn
  exact ⟨Nat.le_findGreatest mem_range_fn hi, Nat.findGreatest_spec (P := fun K => ∀ j ≤ K, P j i) mem_range_fn hi _ le_rfl⟩

theorem height_bound_via_approximation (h : S.structure_lt_m y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.chain_and_tails_property, ∃ y', S.structure_lt_m y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.structure_lt_m y' x ∧ S.ht y' ≤ c := by
  have ε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose x' to_witness y'' rep close low using fun k => approx _ (ε_pos k)
  choose z matrix_int_to_zmod hz scaled_ker_projection using fun k => existence_bounded_height_lam_squared (to_witness k) (rep k)
  have good : ∀ k : ℕ, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z k i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
      S.d.D (z k i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k =>
    ((h.lift_distance_convergence (matrix_int_to_zmod k)).eventually (gt_mem_nhds (close k))).and
      ((mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg (S := S) (matrix_int_to_zmod k).1).1.eventually (gt_mem_nhds ((hz k).trans_lt (low k))))
  obtain ⟨κ, hκ⟩ := decomposition_below_low R.hU good
  have small : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z (κ i) i) / S.lam i < ε ∧
      S.d.D (z (κ i) i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + ε := fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ K] with i ⟨hi, h₁, h₂⟩
    have : 1 / ((κ i : ℝ) + 1) < ε := (Nat.one_div_le_one_div hi).trans_lt hK
    exact ⟨h₁.trans this, h₂.trans (by linarith)⟩
  exact ⟨_, height_bound_under_approximation h (fun i => (matrix_int_to_zmod (κ i)).1.fin i) (fun i => scaled_ker_projection (κ i) i) (lam_squared_big_O S)
    (tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (div_nonneg dist_nonneg (Nat.cast_nonneg _)),
      fun a ha => (small a ha).mono fun i hi => hi.1⟩) fun ε hε => (small ε hε).mono fun i hi => hi.2.le⟩

variable (S) in
theorem truncation_lipschitz_approximation_height (a : ℝ≥0) : LipschitzWith 1 (S.limit_2 a) :=
  (ultraproduct_metric_quotient.exists_lifted_phi _ 1 (S.clamp_operator_lipschitz a) (S.step_of_zero_is_zero a)).choose_spec.1

theorem filter_limit_fixed_point {a : ℝ≥0} (h : S.structure_lt_m y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).is_rat_trunc (a * S.lam i) = y i) : S.limit_2 a x = x := by
  have centre := h.tendsto_norm_smul_seq.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  have bdd : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((y i).is_rat_trunc (a * S.lam i)).is_rat_of 0 ≤ C := by
    refine ⟨C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩
    simpa [asymptotic_bounds_and_scaling.step_of_zero_is_zero, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps] using (S.clamp_operator_lipschitz a i).dist_le_mul (y i) 0
  have e : S.limit_2 a (ultraproduct_metric_quotient.mk ⟨y, ⟨C, hC⟩⟩) = ultraproduct_metric_quotient.mk ⟨_, bdd⟩ :=
    (ultraproduct_metric_quotient.exists_lifted_phi _ 1 (S.clamp_operator_lipschitz a) (S.step_of_zero_is_zero a)).choose_spec.2 _ _ fun _ => rfl
  refine e.trans (ultraproduct_metric_quotient.eq_iff_tendsto_zero.2 (centre.congr' ?_))
  filter_upwards [keep] with i hi
  show dist (y i) (y i).is_rat_of / S.lam i = |1 / (S.lam i : ℝ)| * dist ((y i).is_rat_trunc (a * S.lam i)).is_rat_of (y i)
  rw [hi, abs_inv_mul_eq_div, dist_comm]

theorem monotone_fixed_point_above {a a' : ℝ≥0} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (ha : a + 1 ≤ a') : S.limit_2 a' x = x := by
  obtain ⟨y, rep, hy⟩ := h
  refine filter_limit_fixed_point rep ?_
  filter_upwards [hy, lam_ge_one_parameter_bounds_inequalities S] with i hi hl
  refine (hi.scaled_component_has.mono ?_).norm_bound_idempotent
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₂ : (a : ℝ) + 1 ≤ a' := by exact_mod_cast ha
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (S.lam i))
  push_cast
  nlinarith

end entropy_decomposition_determinant.measure_minkowski_constructions.approximation_height
