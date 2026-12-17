module

public import Proofs.amf_distance_approximation
public import Proofs.asymptotic_closeness_valuation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

namespace ultrafilter_growth_data
variable (R : ultrafilter_growth_data)
def tower_monotonicity_hilbert_irreducibility_nullstellensatz (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def sq_2 (i : ℕ) : ℕ := ⌈R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3⌉₊
theorem eventually_exceeds_constant (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i :=
  ((tendsto_rpow_atTop (by norm_num)).comp ultrafilter_J_tendsto_atTop).eventually_ge_atTop c
theorem J_power_relations : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 2 := by
  filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 0] with i h
  constructor
  · rw [tower_monotonicity_hilbert_irreducibility_nullstellensatz, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [tower_monotonicity_hilbert_irreducibility_nullstellensatz, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem ceiling_cube_bounds : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.sq_2 i ∧ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3 ≤ R.sq_2 i ∧ (R.sq_2 i : ℝ) ≤ 2 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3 := by
  filter_upwards [R.eventually_exceeds_constant 1] with i h
  have h₁ : 1 ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end ultrafilter_growth_data

theorem power_inequality_with_constant {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem diophantine_approximation_bound_measure_minkowski_constructions {A : adelic_structure} {d : entropy_structure A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_c_le_t : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : error_bound_expression_measure_minkowski_constructions d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := power_inequality_with_constant ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have r_log_bound : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have exp_local_factorization : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc error_bound_expression_measure_minkowski_constructions d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := power_inequality_with_constant h_c_le_t t1 (by norm_num)

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
theorem log_J_sandwiched_by_lambda : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i :=
  (S.group_order_times_T_power_bound.and S.lam_bound_exp).filter_mono R.hU
theorem lambda_tends_to_infinity : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.lam_tendsto_at_top_asymptotic_bounds_and_scaling).mono_left R.hU

def good_sequence_condition_witness_weighted_valuation (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (k * R.sq_2 i) ∧ S.d.D (y i) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem base_case_good_sequence (h : S.good_sequence_properties y) : S.good_sequence_condition_witness_weighted_valuation 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.eventually_exceeds_constant c, R.eventually_exceeds_constant (max c' 0), R.eventually_exceeds_constant 1, R.J_power_relations, R.ceiling_cube_bounds, S.log_J_sandwiched_by_lambda] with
    i hc hc' matrix_product_identity_with_ratios h_matrix_product t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((power_inequality_with_constant matrix_product_identity_with_ratios t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 2 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 22 := by ring
      _ ≤ _ := power_inequality_with_constant h_matrix_product t1 (by norm_num)

theorem good_sequence_condition_witness_weighted_valuation.box (h : S.good_sequence_condition_witness_weighted_valuation 1 y) (h' : S.good_sequence_condition_witness_weighted_valuation 1 z) : S.good_sequence_condition_witness_weighted_valuation 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.eventually_exceeds_constant (2 + 8 * S.c₀), R.eventually_exceeds_constant 1, R.ceiling_cube_bounds] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ matrix_product_identity_with_ratios t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.sq_2 i) ▸ r.box r', ?_⟩
  have box := S.d.defect_subadditivity_bound (adelic_structure.geometric_data.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (bounded_iff.2 r) (bounded_iff.2 r')
  simp only [entropy_structure.trivial_defect_eq_D, div_one] at box
  have c0 := S.hA.nonneg
  have r_log_bound : Real.log (2 * R.sq_2 i) ≤ 4 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 23 + R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 23 + S.c₀ * (2 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3) * (4 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left r_log_bound (by positivity)).trans ?_
        gcongr
    _ = 2 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 23 + 8 * S.c₀ * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 6 := by ring
    _ ≤ 2 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 23 + 8 * S.c₀ * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 23 := by ring
    _ ≤ _ := power_inequality_with_constant matrix_product_identity_with_ratios t1 (by norm_num)

theorem approximation_additivity_error (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (3 * R.sq_2 i) ∧
      S.d.D (y i) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (z i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z i) (3 * R.sq_2 i) ∧ S.d.D (z i) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 60) :
    ∀ᶠ p in R.density_zero_filter_primes, dist (S.A.fiber_map_x p.2 (y p.1 ⊞₂ z p.1)) (S.A.fiber_map_x p.2 (y p.1) ⊞₂ S.A.fiber_map_x p.2 (z p.1)) ≤ 1 := by
  refine (eventually_small_and_dist (ρ := fun i => 3 * R.sq_2 i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.eventually_exceeds_constant 6, R.J_power_relations, R.ceiling_cube_bounds] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ relation_implies_algebraicity_lie_lattice_entry_bounds ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := power_inequality_with_constant relation_implies_algebraicity_lie_lattice_entry_bounds (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem good_sequence_condition_witness_weighted_valuation.weak_operator_limit_completion (h : S.good_sequence_condition_witness_weighted_valuation 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (3 * R.sq_2 i) ∧
    S.d.D (y i) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 60 := by
  filter_upwards [h, R.eventually_exceeds_constant 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem eventually_combined_bound_for_k_at_most_two {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.good_sequence_condition_witness_weighted_valuation k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (mass_construction S.A (y · i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (mass_construction S.A (y · i)) (3 * (k * R.sq_2 i)) ∧
      S.d.D (mass_construction S.A (y · i)) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 60) ∧
    ∀ᶠ p in R.density_zero_filter_primes, dist (S.A.fiber_map_x p.2 (mass_construction S.A (y · p.1))) (reduction_mod_p_construction S.A p.2 fun v => S.A.fiber_map_x p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.sq_2 i : ℕ) : ℝ) ≤ 4 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 3 := by
    filter_upwards [R.ceiling_cube_bounds] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.sq_2 i ≤ 2 * R.sq_2 i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), error_bound_expression_measure_minkowski_constructions S.d S.c₀ (y · i) (k * R.sq_2 i) ≤ R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.eventually_exceeds_constant 13, R.eventually_exceeds_constant (5 * S.c₀)] with i h r t₁ t₂
    exact diophantine_approximation_bound_measure_minkowski_constructions S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => mass_approximation_theorem S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, h_sum_bound_4⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.log_sum_bound_prime_subtype err (h_sum_bound_4.mono fun i h => h.1) (by
    filter_upwards [h_sum_bound_4, β, R.eventually_exceeds_constant 1, R.J_power_relations] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.fst_tendsto_ultrafilter_nat.eventually (h_sum_bound_4.and (range.and ((R.eventually_exceeds_constant 48).and R.J_power_relations)))] with
    p hp ⟨h, r, t, e, _⟩
  have prod_type_decidable : 0 < R.tower_monotonicity_hilbert_irreducibility_nullstellensatz p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.sq_2 p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.tower_monotonicity_hilbert_irreducibility_nullstellensatz p.1 ^ 3 / R.tower_monotonicity_hilbert_irreducibility_nullstellensatz p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (power_inequality_with_constant t (by linarith) (by norm_num))

variable (S) in
theorem constant_is_o_lambda_witness_weighted_valuation_2 (c : ℝ) : (fun _ => c) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.lambda_tends_to_infinity.comp R.fst_tendsto_ultrafilter_nat)))
theorem bounded_dist_implies_relation {w w' : S.proper_valuation_subring} (h : ∀ᶠ p in R.density_zero_filter_primes, dist (w p) (w' p) ≤ 1) : S.witt_congruence_pair w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.constant_is_o_lambda_witness_weighted_valuation_2 1)

theorem eq_witness_weighted_valuation (y : Fin 3 → S.A.M.F) : S.triangular_map (y 0) (y 1) (y 2) = mass_construction S.A y := by
  rw [triangular_map]
  congr
  funext v
  fin_cases v <;> rfl
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
