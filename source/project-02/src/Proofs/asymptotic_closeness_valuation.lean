module

public import Proofs.depth_height_properties
public import Proofs.diagram_eval_lipschitz
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)
abbrev bounded_lattice_approximation := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def witt_congruence_pair (w w' : S.bounded_lattice_approximation) : Prop := (fun p => dist (w p) (w' p)) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.bounded_lattice_approximation}

private theorem lam_tendsto_atTop_witness_weighted_valuation_3 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.density_zero_filter_primes atTop := (asymptotic_bounds_and_scaling.lam_tendsto_at_top_asymptotic_bounds_and_scaling S).comp R.fst_tendsto_ultrafilter_nat
private theorem const_is_o_lam (c : ℝ) : (fun _ => c) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp lam_tendsto_atTop_witness_weighted_valuation_3))
private theorem asymptotically_close_of_bound {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.density_zero_filter_primes, dist (w p) (w' p) ≤ e p) : S.witt_congruence_pair w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendsto_perturb {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.density_zero_filter_primes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem witt_congruence_pair.symm (h : S.witt_congruence_pair w w') : S.witt_congruence_pair w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem witt_congruence_pair.trans (h : S.witt_congruence_pair w w') (h' : S.witt_congruence_pair w' w'') : S.witt_congruence_pair w w'' :=
  asymptotically_close_of_bound (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem asymptotically_close_of_eventually_eq (h : ∀ᶠ p in R.density_zero_filter_primes, w p = w' p) : S.witt_congruence_pair w w' :=
  asymptotically_close_of_bound (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem homogeneous_poly_eval_approximation {y} (h : S.homogeneous_eval_membership_relation y x.1) : S.valuation_compatibility_lattice_reduction_main x fun p => S.A.fiber_map_x p.2 (y p.1) :=
  ⟨y, h, asymptotically_close_of_eventually_eq (.of_forall fun _ => rfl)⟩
private theorem valuation_compatibility_lattice_reduction_main.eval_eq_of_approx {y} (h : S.valuation_compatibility_lattice_reduction_main x w) (hy : S.homogeneous_eval_membership_relation y x.1) : S.witt_congruence_pair (fun p => S.A.fiber_map_x p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := asymptotic_bounds_and_scaling.f_is_small_o_lam S (dist_self x.1 ▸ homogeneous_eval_membership_relation.distance_tendsto hy hy')
  refine witt_congruence_pair.trans (asymptotically_close_of_bound (close.comp_tendsto R.fst_tendsto_ultrafilter_nat) (.of_forall fun p => ?_)) e
  simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element p.2).dist_le_mul (y p.1) (y' p.1)
theorem valuation_compatibility_lattice_reduction_main.of_target (h : S.valuation_compatibility_lattice_reduction_main x w) (h' : S.valuation_compatibility_lattice_reduction_main x w') : S.witt_congruence_pair w w' :=
  (h.eval_eq_of_approx (S.rep_satisfies_homogeneous_polynomial_eval x)).symm.trans (h'.eval_eq_of_approx (S.rep_satisfies_homogeneous_polynomial_eval x))
theorem valuation_compatibility_lattice_reduction_main.congr (h : S.valuation_compatibility_lattice_reduction_main x w) (e : S.witt_congruence_pair w w') : S.valuation_compatibility_lattice_reduction_main x w' :=
  h.imp fun _ hy => ⟨hy.1, witt_congruence_pair.trans hy.2 e⟩

private theorem sum_le_partial_sum {y y' : S.A.M.F} {ρ : ℕ} (successor_x : S.A.finite_step_range_condition y) (h_exists_6 : S.A.finite_step_range_condition y') (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ)
    (hy' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.mod_index P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have digit_weight := bounded_iff.2 hy
  have h_bounded_5 := bounded_iff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one successor_x h_exists_6 digit_weight h_bounded_5
  have part := (S.d.summable_log_times one_pos successor_x h_exists_6 digit_weight h_bounded_5).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (adelic_structure.nonneg_three_step_matrix_construction_2 ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have error_term_def := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [entropy_structure.joint_deficiency, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.depth_nonnegative (successor_x.box h_exists_6)]
theorem eventually_small_and_dist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ S.A.finite_step_range_condition (y' i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.density_zero_filter_primes, S.A.mod_index p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.fiber_map_x p.2 (y p.1 ⊞₂ y' p.1)) (S.A.fiber_map_x p.2 (y p.1) ⊞₂ S.A.fiber_map_x p.2 (y' p.1)) ≤ 1 := by
  have top := R.left_kernel_of_one_minus_eps.mono_left R.hU
  have small := R.log_sum_bound_prime_subtype (fun i P => S.A.mod_index P (y i) (y' i))
    (.of_forall fun i P => adelic_structure.nonneg_three_step_matrix_construction_2 P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨successor_x, h_exists_6, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := sum_le_partial_sum successor_x h_exists_6 hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.fst_tendsto_ultrafilter_nat.eventually h, R.fst_tendsto_ultrafilter_nat.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨successor_x, h_exists_6, hy, hy', _, range, _⟩ sigma_tendsto_at_top
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.approximation_error_bound_height_and_prime_bounds one_pos successor_x h_exists_6 (bounded_iff.2 hy) (bounded_iff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact adelic_structure.nonneg_three_step_matrix_construction_2 _ _ _
    _ = 1 := by field_simp

private theorem bigO_le_J {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.left_kernel_of_one_minus_eps.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi sigma_tendsto_at_top one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right sigma_tendsto_at_top pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem ext_is_good.admissible_D_bound {y} (h : S.ext_is_good y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, bigO_le_J (asymptotic_bounds_and_scaling.lam_is_O_j_pow_one_tenth S), bigO_le_J ((asymptotic_bounds_and_scaling.lam_is_O_j_pow_one_tenth S).const_mul_left C),
    asymptotic_bounds_and_scaling.j_at_least_one R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem ext_is_good.exists_extend_R {y y'} (h : S.ext_is_good y) (h' : S.ext_is_good y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ S.A.finite_step_range_condition (y' i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, hρ⟩ := h.range
  obtain ⟨ρ', extend_indexed_option, h_one_le_rho⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [bigO_le_J ((hρ.add h_one_le_rho).add (asymptotic_bounds_and_scaling.const_is_O_j_pow_one_tenth R 1)), h.admissible_D_bound, h'.admissible_D_bound] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (approximation_step_frobenius_approximation_convergence i).mono (by omega), (extend_indexed_option i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem valuation_compatibility_lattice_reduction_main.box (h : S.valuation_compatibility_lattice_reduction_main x w) (h' : S.valuation_compatibility_lattice_reduction_main z w') : S.valuation_compatibility_lattice_reduction_main (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := ext_is_good.exists_extend_R hy.1 hy'.1
  refine ⟨_, (homogeneous_eval_membership_relation.box hy hy').1, asymptotically_close_of_bound ((const_is_o_lam 1).add (e.add e')) ?_⟩
  exact (eventually_small_and_dist hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (shift_isometry _ _ _ _))
theorem valuation_compatibility_lattice_reduction_main.smul (h : S.valuation_compatibility_lattice_reduction_main x w) (t : ℝ≥0) : S.valuation_compatibility_lattice_reduction_main (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := homogeneous_eval_membership_relation.smul hy t
  refine ⟨y', hy', asymptotically_close_of_bound ((const_is_o_lam 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, adelic_structure.proj_smul_x] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure t _ _).le)
theorem valuation_compatibility_lattice_reduction_main.map_4 (h : S.valuation_compatibility_lattice_reduction_main x w) (g : ideal_saturation_main_theorems) : S.valuation_compatibility_lattice_reduction_main (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (homogeneous_eval_membership_relation.map_4 hy g).1, e.congr_left fun p => ?_⟩
  rw [admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, adelic_structure.equivariant_under_to]
  exact (((S.A.res p.2).action_isometry_admissible_group_action (g p.1)).dist_eq _ _).symm
theorem extend_valuation_zero : S.valuation_compatibility_lattice_reduction_main 0 fun _ => 0 :=
  (homogeneous_poly_eval_approximation (x := 0) zero_converges_to_zero).congr (asymptotically_close_of_eventually_eq (.of_forall fun p =>
    norm_eq_zero_iff_normed_cone_structure.1 ((adelic_structure.map_preserves_lattice_configuration_box_element_4 p.2 0).trans norm_zero_normed_cone_structure_2)))

private theorem homogeneous_eval_membership_relation.pairing_tendsto {y y'} (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' z.1) : Tendsto (fun p =>
    normed_smul_metric_space.inner_product_form (S.A.fiber_map_x p.2 (y p.1)) (S.A.fiber_map_x p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 (inner_product_form x z)) := by
  obtain ⟨ρ, hρ⟩ := ext_is_good.exists_extend_R h.1 h'.1
  have low := (homogeneous_eval_membership_relation.inner_product_tendsto h h').comp R.fst_tendsto_ultrafilter_nat
  have top := (tendsto_pow_atTop two_ne_zero).comp (lam_tendsto_atTop_witness_weighted_valuation_3 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (adelic_structure.distance_increases_under_map_lattice_configuration_box_element p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_small_and_dist hρ, R.fst_tendsto_ultrafilter_nat.eventually hρ, R.fst_tendsto_ultrafilter_nat.eventually (asymptotic_bounds_and_scaling.j_at_least_one R)]
    with p hp ⟨successor_x, h_exists_6, hy, hy', _, range, _⟩ one
  have gp := (S.d.approximation_error_bound_height_and_prime_bounds one_pos successor_x h_exists_6 (bounded_iff.2 hy) (bounded_iff.2 hy') p.2).2
  have small : ρ p.1 * S.A.mod_index p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (adelic_structure.nonneg_three_step_matrix_construction_2 _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem homogeneous_eval_membership_relation.linear_tendsto {y} (h : S.homogeneous_eval_membership_relation y x.1) :
    Tendsto (fun p => normed_smul_metric_space.norm_from_origin (S.A.fiber_map_x p.2 (y p.1)) / S.lam p.1) R.density_zero_filter_primes (𝓝 (norm_from_origin x)) :=
  ((homogeneous_eval_membership_relation.tendsto_evaluation_at_limit h).1.comp R.fst_tendsto_ultrafilter_nat).congr fun p => by rw [adelic_structure.map_preserves_lattice_configuration_box_element_4]; rfl
private theorem homogeneous_eval_membership_relation.dist_tendsto {y y'} (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' z.1) : Tendsto (fun p =>
    dist (S.A.fiber_map_x p.2 (y p.1)) (S.A.fiber_map_x p.2 (y' p.1)) / S.lam p.1) R.density_zero_filter_primes (𝓝 (dist x z)) := by
  have sq := (((h.linear_tendsto.pow 2).add (h'.linear_tendsto.pow 2)).sub
    ((h.pairing_tendsto h').const_mul 2)).sqrt
  rw [normed_lattice_class.rep_norm_squared, normed_lattice_class.rep_norm_squared, ← normed_lattice_class.rep_distance_squared, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), dist_sq_formula_geodesic_square_embedding]
  congr 1
  ring

theorem valuation_compatibility_lattice_reduction_main.distance_tendsto (h : S.valuation_compatibility_lattice_reduction_main x w) (h' : S.valuation_compatibility_lattice_reduction_main z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.density_zero_filter_primes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendsto_perturb (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (homogeneous_eval_membership_relation.dist_tendsto hy hy')
theorem valuation_compatibility_lattice_reduction_main.tendsto_evaluation_at_limit (h : S.valuation_compatibility_lattice_reduction_main x w) : Tendsto (fun p => normed_smul_metric_space.norm_from_origin (w p) / S.lam p.1) R.density_zero_filter_primes (𝓝 (norm_from_origin x)) :=
  h.distance_tendsto extend_valuation_zero
theorem valuation_compatibility_lattice_reduction_main.inner_product_tendsto (h : S.valuation_compatibility_lattice_reduction_main x w) (h' : S.valuation_compatibility_lattice_reduction_main z w') :
    Tendsto (fun p => normed_smul_metric_space.inner_product_form (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 (inner_product_form x z)) := by
  rw [normed_lattice_class.up_n_eq_low_iff]
  refine ((((h.tendsto_evaluation_at_limit.pow 2).add (h'.tendsto_evaluation_at_limit.pow 2)).sub ((h.distance_tendsto h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [normed_smul_metric_space.inner_product_form]
  ring
theorem valuation_compatibility_lattice_reduction_main.unique_2 (h : S.valuation_compatibility_lattice_reduction_main x w) (h' : S.valuation_compatibility_lattice_reduction_main z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.distance_tendsto h') (by simp))
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
