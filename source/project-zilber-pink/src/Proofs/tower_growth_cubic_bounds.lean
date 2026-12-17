module
public import Proofs.tower_approximation_distance
public import Proofs.asymptotic_low_rank_witness

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

namespace ultrafilter_growth_data
variable (R : ultrafilter_growth_data)
def trace_norm_weight (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def t_pow_r_eq (i : ℕ) : ℕ := ⌈R.trace_norm_weight i ^ 3⌉₊
theorem eventually_c_le (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.trace_norm_weight i :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (R.left_kernel_of_one_minus_eps.mono_left R.hU)).eventually_ge_atTop c
theorem eventually_J_power_relation : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.trace_norm_weight i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.trace_norm_weight i ^ 2 := by
  filter_upwards [(R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop 1] with i h
  have h0 : 0 ≤ R.J i := by linarith
  constructor <;> rw [trace_norm_weight, ← Real.rpow_natCast, ← Real.rpow_mul h0] <;> norm_num
theorem eventually_cubic_bounds : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.t_pow_r_eq i ∧ R.trace_norm_weight i ^ 3 ≤ R.t_pow_r_eq i ∧ (R.t_pow_r_eq i : ℝ) ≤ 2 * R.trace_norm_weight i ^ 3 := by
  filter_upwards [R.eventually_c_le 1] with i h
  have h3 : 1 ≤ R.trace_norm_weight i ^ 3 := one_le_pow₀ h
  simp only [t_pow_r_eq]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R.trace_norm_weight i ^ 3)]
end ultrafilter_growth_data

theorem power_bound_cs {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem bound_t60 {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_c_le_t : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : error_bound_expression_measure_minkowski_constructions d C y ρ ≤ t ^ 60 := by
  have t1 : (1 : ℝ) ≤ t := by linarith
  have theta_log_map : Real.log (2 * (3 * ρ + 1)) ≤ 2 * (3 * ρ + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_remaining_16 : ∑ v, d.D (y v) ≤ 3 * t ^ 24 := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hD v
  have opaque_implication_3 : (13 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have e : (3 * (ρ : ℝ) + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ t ^ 24 :=
    calc _ ≤ 2 * (3 * (ρ : ℝ) + 1) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left theta_log_map (sq_nonneg (3 * (ρ : ℝ) + 1))]
      _ ≤ 2 * (13 * t ^ 3) ^ 3 := by gcongr; linarith [one_le_pow₀ (n := 3) t1]
      _ ≤ t ^ 4 * t ^ 9 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 9]
      _ ≤ t ^ 24 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)
  have t2 : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  unfold error_bound_expression_measure_minkowski_constructions
  calc _ ≤ C * (3 * (ρ : ℝ) + 1) ^ 2 * (4 * t ^ 24) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (t / 5) * (13 * t ^ 3) ^ 2 * (4 * t ^ 24) := by
      gcongr <;> linarith [one_le_pow₀ (n := 3) t1]
    _ = 676 / 5 * t ^ 31 := by ring
    _ ≤ t ^ 2 * t ^ 31 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 31]
    _ ≤ t ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
theorem eventually_log_J_sandwich : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.trace_norm_weight i := by
  filter_upwards [R.hU S.group_order_times_T_power_bound, R.hU S.lambda_bounded_by_D] with i h h'
  exact ⟨h, h'⟩
theorem tendsto_lam_atTop : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.mono_left R.hU)

def good_sequence_condition_witness_weighted_valuation (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (k * R.t_pow_r_eq i) ∧ S.d.D (y i) ≤ R.trace_norm_weight i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem implies_one (h : S.good_sequence_properties y) : S.good_sequence_condition_witness_weighted_valuation 1 y := by
  obtain ⟨ρ, scaled_ker_projection, hρ⟩ := h.range
  obtain ⟨c, -, hc⟩ := hρ.exists_pos
  obtain ⟨c', c0, hc'⟩ := h.height.exists_pos
  filter_upwards [hc.bound, hc'.bound, R.eventually_J_power_relation, R.eventually_cubic_bounds, S.eventually_log_J_sandwich, R.eventually_c_le 1, R.eventually_c_le c,
    R.eventually_c_le c'] with i hi hi' ⟨left_kernel_of_one_minus_eps, hJ'⟩ ⟨_, minimum_exponential_sum_implies_zero_derivative, _⟩ ⟨_, hl⟩ t1 complex_analytic_bound h_matrix_product
  refine ⟨h.fin i, (scaled_ker_projection i).mono ?_, ?_⟩
  · rw [Real.norm_natCast, hJ', Real.norm_of_nonneg (by positivity)] at hi
    have : (ρ i : ℝ) ≤ R.t_pow_r_eq i := hi.trans ((power_bound_cs complex_analytic_bound t1 (by norm_num : 2 < 3)).trans minimum_exponential_sum_implies_zero_derivative)
    have : ρ i ≤ R.t_pow_r_eq i := by exact_mod_cast this
    omega
  · rw [left_kernel_of_one_minus_eps, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.trace_norm_weight i ^ 20)] at hi'
    calc S.d.D (y i) ≤ c' * ((S.lam i : ℝ) ^ 2 * R.trace_norm_weight i ^ 20) := (le_abs_self _).trans hi'
      _ ≤ c' * (R.trace_norm_weight i ^ 2 * R.trace_norm_weight i ^ 20) := mul_le_mul_of_nonneg_left (by gcongr) c0.le
      _ = c' * R.trace_norm_weight i ^ 22 := by ring
      _ ≤ R.trace_norm_weight i ^ (22 + 1) := power_bound_cs h_matrix_product t1 (by norm_num)

theorem good_sequence_condition_witness_weighted_valuation.box (h : S.good_sequence_condition_witness_weighted_valuation 1 y) (h' : S.good_sequence_condition_witness_weighted_valuation 1 z) : S.good_sequence_condition_witness_weighted_valuation 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.eventually_cubic_bounds, R.eventually_c_le 3, R.eventually_c_le (8 * S.c₀)]
    with i ⟨successor_x, ly, vanishing_on_invertible_R_matrices⟩ ⟨frobenius_lift_degree_bound_result, scalar_mul_preserves_valuation, mk_derivative_from_leibniz⟩ ⟨r1, _, r2⟩ sum_bounded_by_next_growth complex_analytic_bound
  rw [one_mul] at ly scalar_mul_preserves_valuation
  have t1 : (1 : ℝ) ≤ R.trace_norm_weight i := by linarith
  have single_dot_prod : (1 : ℝ) ≤ R.t_pow_r_eq i := by exact_mod_cast r1
  have c0 := S.hA.nonneg
  refine ⟨successor_x.box frobenius_lift_degree_bound_result, by rw [two_mul]; exact ly.box scalar_mul_preserves_valuation, ?_⟩
  have main := S.d.height_subadditivity_with_log_correction (matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv _) S.hA.box one_pos single_dot_prod successor_x frobenius_lift_degree_bound_result (bounded_at_one_iff.2 ly)
    (bounded_at_one_iff.2 scalar_mul_preserves_valuation)
  simp only [entropy_structure.trivial_equals_D, div_one] at main
  have theta_log_map := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * R.t_pow_r_eq i)).trans
      (sub_le_self _ one_pos.le))
    (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ R.t_pow_r_eq i))
  have sq : (R.t_pow_r_eq i : ℝ) ^ 2 ≤ 4 * R.trace_norm_weight i ^ 6 := by nlinarith
  calc _ ≤ R.trace_norm_weight i ^ (22 + 1) + R.trace_norm_weight i ^ (22 + 1) + S.c₀ * R.t_pow_r_eq i * (2 * R.t_pow_r_eq i) := by linarith
    _ = 2 * R.trace_norm_weight i ^ 23 + 2 * S.c₀ * (R.t_pow_r_eq i : ℝ) ^ 2 := by ring
    _ ≤ 2 * R.trace_norm_weight i ^ 23 + 8 * S.c₀ * R.trace_norm_weight i ^ 6 := by nlinarith
    _ ≤ 2 * R.trace_norm_weight i ^ 23 + R.trace_norm_weight i ^ 23 := by gcongr; exact power_bound_cs complex_analytic_bound t1 (by norm_num)
    _ ≤ R.trace_norm_weight i * R.trace_norm_weight i ^ 23 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R.trace_norm_weight i)   23]
    _ = R.trace_norm_weight i ^ (22 + 2) := by ring

theorem eventually_dist_additive_approx (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (3 * R.t_pow_r_eq i) ∧
      S.d.D (y i) ≤ R.trace_norm_weight i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (z i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z i) (3 * R.t_pow_r_eq i) ∧ S.d.D (z i) ≤ R.trace_norm_weight i ^ 60) :
    ∀ᶠ p in R.density_zero_filter_primes, dist (S.A.field_map p.2 (y p.1 ⊞₂ z p.1)) (S.A.field_map p.2 (y p.1) ⊞₂ S.A.field_map p.2 (z p.1)) ≤ 1 := by
  refine (addition_approximation_bound (ρ := fun i => 3 * R.t_pow_r_eq i) ?_).mono fun _ hp => hp.2
  filter_upwards [h, h', R.eventually_J_power_relation, R.eventually_cubic_bounds, R.eventually_c_le 6]
    with i ⟨successor_x, ly, vanishing_on_invertible_R_matrices⟩ ⟨frobenius_lift_degree_bound_result, scalar_mul_preserves_valuation, mk_derivative_from_leibniz⟩ ⟨left_kernel_of_one_minus_eps, _⟩ ⟨r1, _, r2⟩ implies_conjunction_of_properties
  have t1 : (1 : ℝ) ≤ R.trace_norm_weight i := by linarith
  have strip_domain_existence : R.J i ^ 3 = R.trace_norm_weight i ^ 60 := by rw [left_kernel_of_one_minus_eps, ← pow_mul]
  refine ⟨successor_x, frobenius_lift_degree_bound_result, ly, scalar_mul_preserves_valuation, by omega, ?_, strip_domain_existence ▸ vanishing_on_invertible_R_matrices, strip_domain_existence ▸ mk_derivative_from_leibniz⟩
  push_cast
  calc 3 * (R.t_pow_r_eq i : ℝ) ≤ 6 * R.trace_norm_weight i ^ 3 := by linarith
    _ ≤ R.trace_norm_weight i ^ 4 := power_bound_cs implies_conjunction_of_properties t1 (by norm_num)
    _ ≤ R.trace_norm_weight i ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
    _ = R.J i := left_kernel_of_one_minus_eps.symm

theorem good_sequence_condition_witness_weighted_valuation.one_implies_eventual_conditions (h : S.good_sequence_condition_witness_weighted_valuation 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (3 * R.t_pow_r_eq i) ∧
    S.d.D (y i) ≤ R.trace_norm_weight i ^ 60 := by
  filter_upwards [h, R.eventually_c_le 1] with i ⟨f, l, hD⟩ t1
  exact ⟨f, l.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem almost_everywhere_approximation_and_distance_bound {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.good_sequence_condition_witness_weighted_valuation k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (mass_construction S.A (y · i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (mass_construction S.A (y · i)) (3 * (k * R.t_pow_r_eq i)) ∧
      S.d.D (mass_construction S.A (y · i)) ≤ R.trace_norm_weight i ^ 60) ∧
    ∀ᶠ p in R.density_zero_filter_primes, dist (S.A.field_map p.2 (mass_construction S.A (y · p.1))) (reduction_mod_p_construction S.A p.2 fun v => S.A.field_map p.2 (y v p.1)) ≤ 1 := by
  have key : ∀ i, ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      ((∀ v, S.A.finite_step_range_condition (y v i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v i) (k * R.t_pow_r_eq i)) →
      (∀ s : Finset Nat.Primes,
        ∑ P ∈ s, err P * Real.log P ≤ error_bound_expression_measure_minkowski_constructions S.d S.c₀ (y · i) (k * R.t_pow_r_eq i)) ∧
      ∀ P, dist (S.A.field_map P (mass_construction S.A (y · i))) (reduction_mod_p_construction S.A P fun v => S.A.field_map P (y v i)) ^ 2 ≤
        12 * ((k * R.t_pow_r_eq i : ℕ) : ℝ) * err P) := fun i => by
    by_cases hg : ∀ v, S.A.finite_step_range_condition (y v i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v i) (k * R.t_pow_r_eq i)
    · obtain ⟨-, -, -, err, e0, twisted_eval_hom, finset_product_norm_ratio⟩ := diagonal_approximation_error_bound S.hA (fun v => (hg v).1) fun v => (hg v).2
      exact ⟨err, e0, fun _ => ⟨twisted_eval_hom, finset_product_norm_ratio⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hg⟩
  choose err e0 he using key
  have good : ∀ᶠ i in (R.U : Filter ℕ), (∀ v, S.A.finite_step_range_condition (y v i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v i) (k * R.t_pow_r_eq i)) ∧
      error_bound_expression_measure_minkowski_constructions S.d S.c₀ (y · i) (k * R.t_pow_r_eq i) ≤ R.trace_norm_weight i ^ 60 ∧
      12 * ((k * R.t_pow_r_eq i : ℕ) : ℝ) ≤ R.trace_norm_weight i ^ 40 ∧
      R.J i = R.trace_norm_weight i ^ 20 ∧ 1 ≤ R.trace_norm_weight i := by
    filter_upwards [Filter.eventually_all.2 h, R.eventually_cubic_bounds, R.eventually_J_power_relation, R.eventually_c_le 13,
      R.eventually_c_le (5 * S.c₀), R.eventually_c_le 48] with i boolean_component_weight ⟨_, _, r2⟩ ⟨left_kernel_of_one_minus_eps, _⟩ h_val_int_parts_eq complex_analytic_bound h_result_2
    have t1 : (1 : ℝ) ≤ R.trace_norm_weight i := by linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have h_rho_property : ((k * R.t_pow_r_eq i : ℕ) : ℝ) ≤ 4 * R.trace_norm_weight i ^ 3 := by
      push_cast
      nlinarith [(Nat.cast_nonneg (R.t_pow_r_eq i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg k : (0 : ℝ) ≤ _)]
    refine ⟨fun v => ⟨(boolean_component_weight v).1, (boolean_component_weight v).2.1⟩, bound_t60 S.hA.nonneg h_val_int_parts_eq complex_analytic_bound h_rho_property fun v =>
      (boolean_component_weight v).2.2.trans (pow_le_pow_right₀ t1 (by omega)), ?_, left_kernel_of_one_minus_eps, t1⟩
    calc 12 * ((k * R.t_pow_r_eq i : ℕ) : ℝ) ≤ 48 * R.trace_norm_weight i ^ 3 := by linarith
      _ ≤ R.trace_norm_weight i ^ 4 := power_bound_cs h_result_2 t1 (by norm_num)
      _ ≤ R.trace_norm_weight i ^ 40 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨good.mono fun i ⟨hg, hb, _⟩ => ?_, ?_⟩
  · obtain ⟨f, l, hD, -⟩ := diagonal_approximation_error_bound S.hA (fun v => (hg v).1) fun v => (hg v).2
    exact ⟨f, l, hD.trans hb⟩
  have small := R.prime_weighted_sum_bound_ultrafilter_limit_independence err (.of_forall fun i P => e0 i P) (by
    filter_upwards [good] with i ⟨hg, hb, _, left_kernel_of_one_minus_eps, t1⟩ s
    calc _ ≤ _ := (he i hg).1 s
      _ ≤ R.trace_norm_weight i ^ 60 := hb
      _ ≤ R.trace_norm_weight i ^ 80 := pow_le_pow_right₀ t1 (by norm_num)
      _ = R.J i ^ 4 := by rw [left_kernel_of_one_minus_eps, ← pow_mul])
  filter_upwards [small, R.fst_tendsto_ultrafilter_limit_independence_3.eventually good] with p hp ⟨hg, _, h12, left_kernel_of_one_minus_eps, t1⟩
  have chart_det_nonzero : R.trace_norm_weight p.1 ≠ 0 := by positivity
  refine (sq_le_one_iff₀ dist_nonneg).1 (((he p.1 hg).2 p.2).trans ?_)
  calc 12 * ((k * R.t_pow_r_eq p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ R.trace_norm_weight p.1 ^ 40 * (1 / R.J p.1 ^ 2) :=
        mul_le_mul h12 hp (e0 _ _) (by positivity)
    _ = 1 := by rw [left_kernel_of_one_minus_eps, ← pow_mul]; field_simp

variable (S) in
theorem constant_is_o_lambda_witness_weighted_valuation_2 (c : ℝ) : (fun _ => c) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_lam_atTop.comp R.fst_tendsto_ultrafilter_limit_independence_3)))
theorem equivalence_of_close_sections {w w' : S.bounded_lattice_approximation} (h : ∀ᶠ p in R.density_zero_filter_primes, dist (w p) (w' p) ≤ 1) : S.witt_congruence_pair w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by
    rw [one_mul, norm_one, Real.norm_of_nonneg dist_nonneg]
    exact hp)).trans_isLittleO (constant_is_o_lambda_witness_weighted_valuation_2 S 1)

theorem equals_indicator (y : Fin 3 → S.A.M.F) : S.three_way_shifted_sum (y 0) (y 1) (y 2) = mass_construction S.A y := by
  have e : ![y 0, y 1, y 2] = y := by ext v; fin_cases v <;> rfl
  unfold mirror_pair_structure.three_way_shifted_sum
  rw [e]
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
