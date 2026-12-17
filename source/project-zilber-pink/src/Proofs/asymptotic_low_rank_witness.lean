module

public import Proofs.depth_function_bounds
public import Proofs.diagram_dual_map_bounds
import Proofs.asymptotic_big_o_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
abbrev bounded_lattice_approximation := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def witt_congruence_pair (w w' : S.bounded_lattice_approximation) : Prop := (fun p => dist (w p) (w' p)) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.bounded_lattice_approximation}

private theorem constant_is_o_lambda_witness_weighted_valuation_3 (c : ℝ) : (fun _ => c) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) := by
  exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    ((asymptotic_bounds_and_scaling.lam_tendsto_atTop_asymptotic_bounds_and_scaling S).comp R.fst_tendsto_ultrafilter_limit_independence_3)))
private theorem approx_eq_implies {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.density_zero_filter_primes, dist (w p) (w' p) ≤ e p) : S.witt_congruence_pair w w' := by
  refine (IsBigO.of_bound' (h.mono fun p hp => ?_)).trans_isLittleO he
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans (Real.le_norm_self _)
private theorem perturbation_preserves_limit_witness_weighted_valuation {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ}
    (he : e =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.density_zero_filter_primes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 c) := by
  have hd : (fun p => a p - b p) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) :=
    (IsBigO.of_bound' (.of_forall fun p => (h p).trans (Real.le_norm_self _))).trans_isLittleO he
  simpa [sub_div] using ha.sub hd.tendsto_div_nhds_zero
theorem witt_congruence_pair.symm (h : S.witt_congruence_pair w w') : S.witt_congruence_pair w' w := by
  unfold witt_congruence_pair at *
  simpa only [dist_comm] using h
theorem witt_congruence_pair.trans (h : S.witt_congruence_pair w w') (h' : S.witt_congruence_pair w' w'') : S.witt_congruence_pair w w'' := by
  exact approx_eq_implies (IsLittleO.add h h') (.of_forall fun p => dist_triangle _ _ _)
theorem eventually_eq_implies (h : ∀ᶠ p in R.density_zero_filter_primes, w p = w' p) : S.witt_congruence_pair w w' := by
  exact approx_eq_implies (constant_is_o_lambda_witness_weighted_valuation_3 0) (h.mono fun p hp => by simp [hp])
theorem implies_witness_weighted_valuation {y} (h : S.structure_lt_m y x.1) : S.approximable_by_witness x fun p => S.A.field_map p.2 (y p.1) := by
  exact ⟨y, h, (constant_is_o_lambda_witness_weighted_valuation_3 0).congr_left fun p => (dist_self _).symm⟩
theorem approximable_by_witness.Z_satisfies_relation (h : S.approximable_by_witness x w) (h' : S.approximable_by_witness x w') : S.witt_congruence_pair w w' := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y₀, h₀, hn'⟩ := h'
  have lim : Tendsto (fun i => dist (y i) (y₀ i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self] using structure_lt_m.lift_distance_convergence hy h₀
  refine witt_congruence_pair.trans (witt_congruence_pair.symm (w := fun p => S.A.field_map p.2 (y p.1)) hn) (witt_congruence_pair.trans (approx_eq_implies
    ((asymptotic_bounds_and_scaling.ratio_tendsto_zero_implies_little_o S lim).comp_tendsto R.fst_tendsto_ultrafilter_limit_independence_3) (.of_forall fun p => ?_)) hn')
  simpa using (matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element p.2).dist_le_mul (y p.1) (y₀ p.1)
theorem approximable_by_witness.congr (h : S.approximable_by_witness x w) (e : S.witt_congruence_pair w w') : S.approximable_by_witness x w' := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy, witt_congruence_pair.trans (w := fun p => S.A.field_map p.2 (y p.1)) hn e⟩
theorem addition_approximation_bound {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ S.A.finite_step_range_condition (y' i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧
      matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.density_zero_filter_primes, S.A.vec_single_of_vanishing p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.field_map p.2 (y p.1 ⊞₂ y' p.1))
        (S.A.field_map p.2 (y p.1) ⊞₂ S.A.field_map p.2 (y' p.1)) ≤ 1 := by
  have hc := S.hA.nonneg
  have h_j_eventually_ge := (ultrafilter_growth_data.tendsto_R_J_atTop (R := R)).eventually_ge_atTop (8 + 2 * S.c₀)
  refine ((R.prime_weighted_sum_bound_ultrafilter_limit_independence _ (.of_forall fun i P => matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P (y i) (y' i))
    ((h.and h_j_eventually_ge).mono fun i ⟨⟨successor_x, h_exists_3, hy, hy', h1, hρ, hD, hD'⟩, left_kernel_of_one_minus_eps⟩ s => ?_)).and
    (R.fst_tendsto_ultrafilter_limit_independence_3.eventually (h.and h_j_eventually_ge))).mono
      fun p ⟨hp, ⟨successor_x, h_exists_3, hy, hy', _, hρ, _⟩, left_kernel_of_one_minus_eps⟩ => ⟨hp, ?_⟩
  · have box := S.hA.box _ _ 1 _ one_pos (by exact_mod_cast h1) successor_x h_exists_3 (bounded_at_one_iff.2 hy)
      (bounded_at_one_iff.2 hy')
    have := (S.d.summable_log_bilinear one_pos successor_x h_exists_3 (bounded_at_one_iff.2 hy)
      (bounded_at_one_iff.2 hy')).sum_le_tsum s fun P _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P _ _)
    have := mul_le_mul_of_nonneg_left (Real.log_le_self (x := 2 * ρ i / 1) (by positivity))
      (mul_nonneg hc (Nat.cast_nonneg (ρ i)))
    have h3 := pow_nonneg (by linarith : 0 ≤ R.J i) 3
    simp only [entropy_structure.joint_deficiency] at box
    beta_reduce
    simp only [mul_comm (S.A.vec_single_of_vanishing _ _ _)]
    linarith [S.d.D_nonneg_witness_weighted_valuation (successor_x.box h_exists_3), mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) hρ 2) hc, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith :
      1 ≤ R.J i) (by norm_num : 2 ≤ 3)) hc, mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps h3]
  · refine (sq_le_one_iff₀ dist_nonneg).1 ((S.d.projection_distance_and_join_bound one_pos successor_x h_exists_3 (bounded_at_one_iff.2 hy)
      (bounded_at_one_iff.2 hy') p.2).1.trans ?_)
    have hcol := matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 p.2 (y p.1) (y' p.1)
    beta_reduce at hp
    rw [le_div_iff₀ (by nlinarith)] at hp
    nlinarith [mul_nonneg hcol (by linarith : 0 ≤ R.J p.1)]
private theorem big_o_power_le_J {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have left_kernel_of_one_minus_eps := ultrafilter_growth_data.tendsto_R_J_atTop (R := R)
  filter_upwards [hC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp left_kernel_of_one_minus_eps).eventually_ge_atTop C,
    left_kernel_of_one_minus_eps.eventually_gt_atTop 0] with i hi hb h0
  have h1 := Real.rpow_nonneg h0.le (1 / 10 : ℝ)
  have e : R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) = R.J i := by
    rw [← Real.rpow_add h0]; norm_num
  replace hb : C ≤ R.J i ^ (9 / 10 : ℝ) := hb
  rw [Real.norm_of_nonneg h1] at hi
  linarith [Real.le_norm_self (f i), mul_le_mul_of_nonneg_right hb h1]
private theorem good_sequence_properties.log_bound_by_G_seventh {y} (h : S.good_sequence_properties y) :
    ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, big_o_power_le_J ((asymptotic_bounds_and_scaling.lam_big_o_J_pow_one_tenth S).const_mul_left (max C 1)),
    asymptotic_bounds_and_scaling.j_at_least_one R] with i hi hl left_kernel_of_one_minus_eps
  have hm := (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right C 1)).trans hl
  have j_squared_eq_neg_one : 0 ≤ R.J i := by linarith
  rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg j_squared_eq_neg_one] at hi
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  nlinarith [(Real.le_norm_self (S.d.D (y i))).trans hi, le_max_left C 1, mul_nonneg h0 j_squared_eq_neg_one,
    mul_nonneg (mul_nonneg h0 h0) j_squared_eq_neg_one, sq_nonneg (R.J i)]
theorem approximable_by_witness.box (h : S.approximable_by_witness x w) (h' : S.approximable_by_witness z w') : S.approximable_by_witness (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  obtain ⟨ρ, scaled_ker_projection, hρ⟩ := hy.1.range
  obtain ⟨ρ', option_extension, h_one_le_rho_2⟩ := hy'.1.range
  have of_le : ∀ {u : S.A.M.F} {r r' : ℕ}, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations u r → r ≤ r' → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations u r' :=
    fun {u r r'} hu hr => ⟨hu.1, top_unique (hu.2.1 ▸ u.anti (by simpa using hr)),
      le_bot_iff.1 (hu.2.2 ▸ u.anti (by simpa using hr))⟩
  refine ⟨_, (structure_lt_m.box hy hy').1, approx_eq_implies ((constant_is_o_lambda_witness_weighted_valuation_3 1).add (hn.add hn'))
    ((addition_approximation_bound (ρ := fun i => ρ i + ρ' i + 1) ?_).mono fun p hp =>
      (dist_triangle _ _ _).trans (add_le_add hp.2 (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)))⟩
  filter_upwards [big_o_power_le_J ((hρ.add h_one_le_rho_2).add (asymptotic_bounds_and_scaling.constant_big_o_J_pow_one_tenth R 1)),
    good_sequence_properties.log_bound_by_G_seventh hy.1, good_sequence_properties.log_bound_by_G_seventh hy'.1] with i hi hD hD'
  exact ⟨hy.1.fin i, hy'.1.fin i, of_le (scaled_ker_projection i) (by omega), of_le (option_extension i) (by omega), by omega,
    by push_cast; linarith, hD, hD'⟩
theorem approximable_by_witness.smul (h : S.approximable_by_witness x w) (t : ℝ≥0) : S.approximable_by_witness (t • x) fun p => t • w p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', -, Z_satisfies_relation, -⟩ := structure_lt_m.smul hy t
  exact ⟨y', hy', approx_eq_implies ((constant_is_o_lambda_witness_weighted_valuation_3 2).add (hn.const_mul_left t)) (.of_forall fun p =>
    (dist_triangle _ (S.A.field_map p.2 (t • y p.1)) _).trans (add_le_add
      (((matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element p.2).dist_le_mul _ _).trans (by simpa using Z_satisfies_relation p.1))
      (le_of_eq (by rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal]))))⟩
theorem approximable_by_witness.map_submodule_by_linear (h : S.approximable_by_witness x w) (g : ideal_saturation_main_theorems) : S.approximable_by_witness (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨_, (structure_lt_m.map_submodule_by_linear hy g).1, hn.congr_left fun p => ?_⟩
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, matroid_structure_entropy_decomposition_determinant_3.restriction_commutes_with_map]
  exact (((S.A.res p.2).action_isometry_admissible_group_action (g p.1)).dist_eq _ _).symm
theorem projection_preserves_zero : S.approximable_by_witness 0 fun _ => 0 := by
  have h0 : ∀ P, S.A.field_map P 0 = 0 := fun P => step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _
  exact ⟨fun _ => 0, zero_is_approximable_witness_weighted_valuation, (constant_is_o_lambda_witness_weighted_valuation_3 0).congr_left fun p => by simp [h0]⟩
private theorem tendsto_normalized_map {y} (h : S.structure_lt_m y x.1) :
    Tendsto (fun p => normed_smul_metric_space.p_adic_norm_formula (S.A.field_map p.2 (y p.1)) / S.lam p.1) R.density_zero_filter_primes (𝓝 (p_adic_norm_formula x)) :=
  ((structure_lt_m.tendsto_norm_smul_seq h).1.comp R.fst_tendsto_ultrafilter_limit_independence_3).congr fun p => by
    simp only [Function.comp_apply, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
private theorem structure_lt_m.tendsto_dist_ratio_under_vanishing {y y'} (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' z.1) :
    Tendsto (fun p =>
    dist (S.A.field_map p.2 (y p.1)) (S.A.field_map p.2 (y' p.1)) / S.lam p.1) R.density_zero_filter_primes (𝓝 (dist x z)) := by
  obtain ⟨w, hw, hn⟩ := approximable_by_witness.box (implies_witness_weighted_valuation h) (implies_witness_weighted_valuation h')
  have lim := ((((tendsto_normalized_map h).pow 2).const_mul 2).add (((tendsto_normalized_map h').pow 2).const_mul 2)).sub
    ((perturbation_preserves_limit_witness_weighted_valuation hn (fun p => by unfold normed_smul_metric_space.p_adic_norm_formula; exact abs_dist_sub_le _ _ _) (tendsto_normalized_map hw)
    (b := fun p => normed_smul_metric_space.p_adic_norm_formula (S.A.field_map p.2 (y p.1) ⊞₂ S.A.field_map p.2 (y' p.1)))).pow 2) |>.sqrt
  rw [show 2 * p_adic_norm_formula x ^ 2 + 2 * p_adic_norm_formula z ^ 2 - p_adic_norm_formula (x ⊞ z) ^ 2 = dist x z ^ 2 by
    rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.box_inner_product, normed_lattice_class.integral_distance_squared_formula]; ring,
    Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg (S.lam p.1)))]
  simp only [div_pow, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_sq_expansion]
  ring_nf
theorem approximable_by_witness.lift_distance_convergence (h : S.approximable_by_witness x w) (h' : S.approximable_by_witness z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.density_zero_filter_primes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  refine perturbation_preserves_limit_witness_weighted_valuation (hn.add hn') (fun p => ?_) (structure_lt_m.tendsto_dist_ratio_under_vanishing hy hy')
  beta_reduce
  rw [← Real.dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem approximable_by_witness.tendsto_norm_smul_seq (h : S.approximable_by_witness x w) :
    Tendsto (fun p => normed_smul_metric_space.p_adic_norm_formula (w p) / S.lam p.1) R.density_zero_filter_primes (𝓝 (p_adic_norm_formula x)) := by
  obtain ⟨y, hy, hn⟩ := h
  refine perturbation_preserves_limit_witness_weighted_valuation hn (fun p => ?_) (tendsto_normalized_map hy)
  beta_reduce
  exact abs_dist_sub_le _ _ _
theorem approximable_by_witness.binary_op_continuous (h : S.approximable_by_witness x w) (h' : S.approximable_by_witness z w') :
    Tendsto (fun p => normed_smul_metric_space.fin_sum_inclusion (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 (fin_sum_inclusion x z)) := by
  have lim := ((h.tendsto_norm_smul_seq.pow 2).add (h'.tendsto_norm_smul_seq.pow 2)).sub
    ((h.lift_distance_convergence h').pow 2) |>.div_const 2
  rw [← normed_lattice_class.invariant_2] at lim
  refine lim.congr fun p => ?_
  simp only [normed_smul_metric_space.fin_sum_inclusion, div_pow]
  ring
theorem approximable_by_witness.lift_ae_eq_implies_eq (h : S.approximable_by_witness x w) (h' : S.approximable_by_witness z w) : x = z := by
  have lim := h.lift_distance_convergence h'
  simp only [dist_self, zero_div] at lim
  exact dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds lim).symm
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
