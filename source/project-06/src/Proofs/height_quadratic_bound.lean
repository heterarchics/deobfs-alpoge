module

public import Proofs.siegel_lemma_data
public import Proofs.arithmetic_configuration
import Proofs.lam_ratio_tendsto

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R}

def sl3_generators (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem neg_indices_injective_mod_p (k : ℕ) : Function.Injective (sl3_generators k) := fun v w h => by
  simp only [sl3_generators] at h
  exact Fin.ext (by omega)

def den : place_type_measure_minkowski_constructions → integer_sequences
  | .fin _ => 1
  | .inf u => card_le_pow_self u
theorem p_map_decomposition (𝔭 : place_type_measure_minkowski_constructions) (X Y : indexed_integer_family_abbrev) : 𝔭.submodule_x X Y = den 𝔭 • X + 𝔭.wt_sum • Y := by
  cases 𝔭 <;> simp [place_type_measure_minkowski_constructions.submodule_x, den, place_type_measure_minkowski_constructions.wt_sum]
theorem num_den_coprime_to_R {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) : R.subexponential_growth_ultrafilter_limit_independence 𝔭.wt_sum ∧ R.subexponential_growth_ultrafilter_limit_independence (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, ultrafilter_growth_data.const_ultrafilter_limit_independence 1⟩, ⟨ultrafilter_growth_data.const_ultrafilter_limit_independence 1, h.2.1⟩]
theorem num_den_coprime_eventually {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.wt_sum i) (den 𝔭 i) ∧ ∀ v, 𝔭.wt_sum i ≠ sl3_generators k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem depth_tendsto_nonneg {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.tendsto_log_approximation

theorem height_quadratic_bound {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.homogeneous_eval_membership_relation y x.1) (hz : S.homogeneous_eval_membership_relation z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * normed_smul_metric_space.poly_resultant (y i).shift_by_neg_mean ^ 2 -
      k * (L i * normed_smul_metric_space.poly_resultant (z i).shift_by_neg_mean * normed_smul_metric_space.poly_resultant (y i).shift_by_neg_mean) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * poly_resultant x ^ 2 - k * (l * poly_resultant c * poly_resultant x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (mirror_pair_structure.homogeneous_eval_membership_relation.tendsto_evaluation_at_limit hy).2.1
  have nz := (mirror_pair_structure.homogeneous_eval_membership_relation.tendsto_evaluation_at_limit hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (mirror_pair_structure.good_sequence_properties.ht_well_defined_and_nonneg hy.1).1).sub ((mirror_pair_structure.good_sequence_properties.ht_well_defined_and_nonneg hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.siegel_lemma_data_witness_weighted_valuation Z α γ w (k + 1) (sl3_generators k) a)

abbrev scaled_lambda_ceil (S : mirror_pair_structure R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem E_i_discriminant_bound (i : ℕ) : arithmetic_configuration S.d (F.E i) (scaled_lambda_ceil S a i) (S.d.D (F.shifted_argument i)) (normed_smul_metric_space.poly_resultant (F.shifted_argument i).shift_by_neg_mean) where
  degree_shifted_map v := by rw [F.degree_shifted_map, sl3_generators, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.degree_invariant_under_torsor _ (F.rep.1.fin i)
  norm v := by
    have shift_by_neg_mean : (F.g v i • F.shifted_argument i).shift_by_neg_mean = F.g v i • (F.shifted_argument i).shift_by_neg_mean := by
      rw [admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, admissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]; rfl
    rw [F.z, shift_by_neg_mean, normed_smul_metric_space.poly_resultant, normed_smul_metric_space.poly_resultant, ← dist_smul (F.g v i) (F.shifted_argument i).shift_by_neg_mean 0, admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold _ _ 0,
      admissible_structure_entropy_decomposition_determinant.action_fixes_zero]

theorem E_i_z_zero (i : ℕ) : (F.E i).z 0 = F.shifted_argument i := by
  rw [F.z, F.weight_at_most_one 0 rfl, Pi.one_apply, one_smul]

theorem c0_tendsto_zero : Tendsto (fun i => error_term_polynomial S.c₀ (k + 1) (scaled_lambda_ceil S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.H_eq_via_subtype]
  exact weighted_ratio_tends_to_zero _ _ _ (ceil_lam_upper_bound S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem fin_depth_height_inequality_arithmetic_config_height_2 {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hy : S.homogeneous_eval_membership_relation y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ef (int_pair_to_rat_pair (u i, 1))) :
    (place_type_measure_minkowski_constructions.fin u).depth R * poly_resultant x ^ 2 - k * ((place_type_measure_minkowski_constructions.fin u).depth R * poly_resultant (S.is_unit_dilation a (S.K Z w)) * poly_resultant x) + S.ht y -
      (k + 1) * S.ht F.shifted_argument ≤ (place_type_measure_minkowski_constructions.fin u).depth R * (S.eval_sparse_power_series _).eval_right_branch x ((S.eval_sparse_power_series (.fin u)).ν (S.is_unit_dilation a (S.K Z w))) := by
  have zero : (place_type_measure_minkowski_constructions.fin 1).depth R = 0 := by
    simpa [place_type_measure_minkowski_constructions.depth, place_type_measure_minkowski_constructions.u, ultrafilter_growth_data.weight_function_sieve_bilinear_intersection_axioms] using ultrafilter_growth_data.limit_of_eventually_constant (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have power_param := S.pairing_factorization_power u 1 u 1 x (S.is_unit_dilation a (S.K Z w)) (by simp) hu zero (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (by simp)
  rw [Nat.cast_one, one_smul] at power_param
  rw [← power_param]
  refine height_quadratic_bound hy F.rep (depth_tendsto_nonneg hu).1 (S.tendsto_limit_equals_pairing hu.2.1 hy F.rep) (c0_tendsto_zero F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [E_i_z_zero, place_type_measure_minkowski_constructions.u] using (E_i_discriminant_bound F i).fin S.hA.elliptic_height_decomp hi

theorem inf_depth_height_inequality_arithmetic_config_height_2 {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) (hy : S.homogeneous_eval_membership_relation y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ef (int_pair_to_rat_pair (1, u i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (F.E i).total_rank_sum) :
    (place_type_measure_minkowski_constructions.inf u).depth R * poly_resultant x ^ 2 - k * ((place_type_measure_minkowski_constructions.inf u).depth R * poly_resultant (S.is_unit_dilation a (S.K Z w)) * poly_resultant x) + S.ht y -
      (k + 1) * S.ht F.shifted_argument ≤ (place_type_measure_minkowski_constructions.inf u).depth R * (S.eval_sparse_power_series _).eval_right_branch x ((S.eval_sparse_power_series (.inf u)).ν (S.is_unit_dilation a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ((k + 1) * scaled_lambda_ceil S a i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (F.shifted_argument i) (scaled_lambda_ceil S a i) ∧
      (((k + 1) * scaled_lambda_ceil S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (scaled_lambda_ceil S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, ceil_lam_upper_bound S (2 * a)] with i e hi hr
    have sigma_tendsto_at_top : (((k + 1) * scaled_lambda_ceil S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, sigma_tendsto_at_top, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) sigma_tendsto_at_top, ?_⟩
    · simpa [matrix_step_filtration_foundations.atlas_data_structure.total_rank_sum, F.range, scaled_lambda_ceil] using e.2
    · simpa only [E_i_z_zero, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (depth_tendsto_nonneg hu).1.mul
    ((S.infinite_case_property hu).cross_entropy_sum x (S.is_unit_dilation a (S.K Z w)) y F.shifted_argument _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine height_quadratic_bound hy F.rep (depth_tendsto_nonneg hu).1
    (G := fun i => S.d.cross_entropy_sum (y i) (F.shifted_argument i) ((k + 1) * scaled_lambda_ceil S a i) (scaled_lambda_ceil S a i) (u i)) (lim.congr' ?_)
    (c0_tendsto_zero F) k ?_
  · filter_upwards [log] with i hi
    simp only [place_type_measure_minkowski_constructions.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [E_i_z_zero, place_type_measure_minkowski_constructions.u] using (E_i_discriminant_bound F i).combine_x S.hA.elliptic_height_decomp hi

theorem general_depth_height_inequality_arithmetic_config_height_2 {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hy : S.homogeneous_eval_membership_relation y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ef (int_pair_to_rat_pair (𝔭.wt_sum i, den 𝔭 i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (F.E i).total_rank_sum) :
    𝔭.depth R * poly_resultant x ^ 2 - k * (𝔭.depth R * poly_resultant (S.K Z w) * poly_resultant x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.eval_sparse_power_series 𝔭).eval_right_branch x ((S.eval_sparse_power_series 𝔭).ν (S.is_unit_dilation a (S.K Z w))) := by
  have main : 𝔭.depth R * poly_resultant x ^ 2 - k * (𝔭.depth R * poly_resultant (S.is_unit_dilation a (S.K Z w)) * poly_resultant x) + S.ht y -
      (k + 1) * S.ht F.shifted_argument ≤ 𝔭.depth R * (S.eval_sparse_power_series 𝔭).eval_right_branch x ((S.eval_sparse_power_series 𝔭).ν (S.is_unit_dilation a (S.K Z w))) := by
    cases 𝔭
    exacts [fin_depth_height_inequality_arithmetic_config_height_2 F h hy (e.mono fun _ => And.left), inf_depth_height_inequality_arithmetic_config_height_2 F h hy e]
  have depth := (depth_tendsto_nonneg h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.flow_decreases_measure a _, S.depth_bounded_by_height hy, F.ht]

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
