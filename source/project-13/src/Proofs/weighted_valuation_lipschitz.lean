module

public import Proofs.separation_quotient_norm
public import Proofs.ultrafilter_prime_limit
import Proofs.evaluation_lipschitz_scaling
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space asymptotic_bounds_and_scaling
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
abbrev weighted_l1_ball := entropy_decomposition_determinant.measure_minkowski_constructions.weighted_l1_ball R S.lam S.A
abbrev good_sequence_properties := entropy_decomposition_determinant.measure_minkowski_constructions.good_sequence_properties S.d R S.lam
abbrev homogeneous_eval_membership_relation := entropy_decomposition_determinant.measure_minkowski_constructions.homogeneous_eval_membership_relation S.d R S.lam
abbrev specialized_witness_weighted_valuation_3 := entropy_decomposition_determinant.measure_minkowski_constructions.specialized_witness_weighted_valuation_3 S.d R S.lam
abbrev chain_and_tails_property := entropy_decomposition_determinant.measure_minkowski_constructions.chain_and_tails_property S.d R S.lam
abbrev scaled_metric := entropy_decomposition_determinant.measure_minkowski_constructions.scaled_metric S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := ultrafilter_limit_ennreal R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem scalar_mult_lipschitz (g : ideal_saturation_main_theorems) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action (g i)).lipschitzWith
theorem action_fixes_zero (g : ideal_saturation_main_theorems) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, admissible_structure_entropy_decomposition_determinant.action_fixes_zero, dist_self, mul_zero]⟩
def limit_scalar_mult (g : ideal_saturation_main_theorems) : S.weighted_l1_ball → S.weighted_l1_ball := (ultraproduct_metric_quotient.exists_map_indexed (fun i y => g i • y) 1 (S.scalar_mult_lipschitz g) (S.action_fixes_zero g)).choose
theorem clamp_operator_lipschitz (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.is_unit_dilation (a * S.lam i)).shift_by_neg_mean :=
  .of_dist_le_mul fun y z => (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (sub_unit_has_trivial_valuation S.A) _ _).trans ((step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz _).dist_le_mul y z)
theorem evaluation_of_zero_is_zero (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).is_unit_dilation (a * S.lam i)).shift_by_neg_mean) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [asymptotic_bounds_and_scaling.evaluation_of_zero_is_zero, step_function_structure_entropy_decomposition_determinant.zero_eq_zero_orthogonal_pair_lattice_steps, dist_self, mul_zero]⟩
def limit_2 (a : ℝ≥0) : S.weighted_l1_ball → S.weighted_l1_ball :=
  (ultraproduct_metric_quotient.exists_map_indexed (fun i y => (y.is_unit_dilation (a * S.lam i)).shift_by_neg_mean) 1 (S.clamp_operator_lipschitz a) (S.evaluation_of_zero_is_zero a)).choose

private abbrev main_hypothesis_structure_main_estimates_and_descent_3 := ultrafilter_bounded_data R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem limit_scalar_mult_lipschitz (g : ideal_saturation_main_theorems) : LipschitzWith 1 (S.limit_scalar_mult g) :=
  (ultraproduct_metric_quotient.exists_map_indexed _ 1 (S.scalar_mult_lipschitz g) (S.action_fixes_zero g)).choose_spec.1

private def main_hypothesis_structure_main_estimates_and_descent_3.map {S : mirror_pair_structure R} (f : ℕ → S.A.M.F → S.A.M.F) (realized_L_lipschitz : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.main_hypothesis_structure_main_estimates_and_descent_3) : S.main_hypothesis_structure_main_estimates_and_descent_3 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (realized_L_lipschitz i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def main_hypothesis_structure_main_estimates_and_descent_3.map_scalar_mult {S : mirror_pair_structure R} (g : ideal_saturation_main_theorems) : S.main_hypothesis_structure_main_estimates_and_descent_3 → S.main_hypothesis_structure_main_estimates_and_descent_3 :=
  main_hypothesis_structure_main_estimates_and_descent_3.map (fun i y => g i • y) (S.scalar_mult_lipschitz g) fun i => S.A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero (g i)
private def main_hypothesis_structure_main_estimates_and_descent_3.is_unit_dilation {S : mirror_pair_structure R} (a : ℝ≥0) : S.main_hypothesis_structure_main_estimates_and_descent_3 → S.main_hypothesis_structure_main_estimates_and_descent_3 :=
  main_hypothesis_structure_main_estimates_and_descent_3.map (fun i y => (y.is_unit_dilation (a * S.lam i)).shift_by_neg_mean) (S.clamp_operator_lipschitz a) fun i => by rw [asymptotic_bounds_and_scaling.evaluation_of_zero_is_zero, step_function_structure_entropy_decomposition_determinant.zero_eq_zero_orthogonal_pair_lattice_steps]

private theorem limit_scalar_mult_commutes (g : ideal_saturation_main_theorems) (p : S.main_hypothesis_structure_main_estimates_and_descent_3) : S.limit_scalar_mult g (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.map_scalar_mult g) :=
  (ultraproduct_metric_quotient.exists_map_indexed _ 1 (S.scalar_mult_lipschitz g) (S.action_fixes_zero g)).choose_spec.2 p _ fun _ => rfl
private theorem limit_commutes (a : ℝ≥0) (p : S.main_hypothesis_structure_main_estimates_and_descent_3) : S.limit_2 a (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.is_unit_dilation a) :=
  (ultraproduct_metric_quotient.exists_map_indexed _ 1 (S.clamp_operator_lipschitz a) (S.evaluation_of_zero_is_zero a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.weighted_l1_ball} {y y' : ℕ → S.A.M.F}
private theorem main_hypothesis_structure_main_estimates_and_descent_3.distance_tendsto (p q : S.main_hypothesis_structure_main_estimates_and_descent_3) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (ultraproduct_metric_quotient.mk p) (ultraproduct_metric_quotient.mk q))) :=
  (ultraproduct_metric_quotient.distance_tendsto p q).congr fun i => inv_lam_mul_eq_div_lam S i _

private theorem main_hypothesis_structure_main_estimates_and_descent_3.rep (p : S.main_hypothesis_structure_main_estimates_and_descent_3) (h : S.good_sequence_properties y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.homogeneous_eval_membership_relation y (ultraproduct_metric_quotient.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, ultraproduct_metric_quotient.eq_iff_tendsto_zero.2 (e.congr fun i => (inv_lam_mul_eq_div_lam S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [inv_lam_mul_eq_div_lam] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem little_o_preserved_by_close_approximation_witness_weighted_valuation_2 (h : (fun i => (y i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).step_mean - (y' i).step_mean) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist (sub_unit_has_trivial_valuation S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (f_is_small_o_lam S e))

private theorem asymptotically_close_of_bound {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  bounded_seq_div_lambda_tendsto_zero S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem good_sequence_properties.d_bound_big_o_lambda_sq_times_J (h : S.good_sequence_properties y) (fin : ∀ i, S.A.finite_step_range_condition (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.depth_nonnegative (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem homogeneous_eval_membership_relation.distance_tendsto (h : S.homogeneous_eval_membership_relation y x) (h' : S.homogeneous_eval_membership_relation y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact main_hypothesis_structure_main_estimates_and_descent_3.distance_tendsto ⟨y, b⟩ ⟨y', b'⟩
theorem homogeneous_eval_membership_relation.inner_product_tendsto (h : S.homogeneous_eval_membership_relation y x) (h' : S.homogeneous_eval_membership_relation y' z) :
    Tendsto (fun i => normed_smul_metric_space.inner_product_form (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.inner_product_form x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (ultraproduct_metric_quotient.inner_product_tendsto ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem homogeneous_eval_membership_relation.tendsto_evaluation_at_limit (h : S.homogeneous_eval_membership_relation y x) :
    Tendsto (fun i => normed_smul_metric_space.norm_from_origin (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.norm_from_origin x)) ∧
    Tendsto (fun i => normed_smul_metric_space.norm_from_origin (y i).shift_by_neg_mean / S.lam i) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.norm_from_origin x)) ∧
    Tendsto (fun i => dist (y i) (y i).shift_by_neg_mean / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).shift_by_neg_mean / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self_eq_abs (sub_unit_has_trivial_valuation S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have rational_linear_map_integrality : Tendsto (fun i => normed_smul_metric_space.norm_from_origin (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.norm_from_origin x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (ultraproduct_metric_quotient.tendsto_evaluation_at_limit ⟨y, b⟩).congr fun i => inv_lam_mul_eq_div_lam S i _
  refine ⟨rational_linear_map_integrality, rational_linear_map_integrality.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem good_sequence_properties.ht_well_defined_and_nonneg (h : S.good_sequence_properties y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := big_O_implies_eventually_bounded_ratio S h.height
  have lim := ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U hC
  exact ⟨lim, ge_of_tendsto lim ((d_positive S).mono fun i hi => div_nonneg (S.d.depth_nonnegative (h.fin i)) hi.le)⟩
theorem good_sequence_properties.Lp_has_measurable_rep (h : S.good_sequence_properties y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), normed_smul_metric_space.norm_from_origin (y i) ≤ C * S.lam i) :
    ∃ x, S.homogeneous_eval_membership_relation y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, lam_at_least_1 S] with i hi h₁
  rwa [inv_lam_mul_eq_div_lam, div_le_iff₀ (by linarith)]
theorem homogeneous_eval_membership_relation.approximable_implies_cauchy (h : S.homogeneous_eval_membership_relation y x) (h' : S.good_sequence_properties y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.homogeneous_eval_membership_relation y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact main_hypothesis_structure_main_estimates_and_descent_3.rep ⟨y, b⟩ h' e
theorem modification_preserving_limit_class (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.good_sequence_properties y' ∧ (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.finite_step_range_condition (y' i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.zero_2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2.weight_dominate (Nat.zero_le _)⟩]
  have T_r_determine_point : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (T_r_determine_point.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (T_r_determine_point.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, T_r_determine_point⟩
private theorem good_sequence_properties.ht_monotone_in_diameter (h : S.good_sequence_properties y) (h' : S.good_sequence_properties y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.ht_well_defined_and_nonneg.1 (h.ht_well_defined_and_nonneg.1.const_mul t) ((d_positive S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem zero_converges_to_zero : S.homogeneous_eval_membership_relation (fun _ => 0) 0 :=
  ⟨⟨fun _ => .zero_2, ⟨fun _ => 0, fun _ => .zero_2, const_is_O_j_pow_one_tenth R _⟩,
    by simpa only [step_function_structure_entropy_decomposition_determinant.mass_zero] using isLittleO_zero _ _,
    by simpa only [S.d.diameter_zero] using isBigO_zero _ _⟩, _, ultraproduct_metric_quotient.ultrametric_quotient_zero_mk⟩
private theorem good_sequence_properties.box (h : S.good_sequence_properties y) (h' : S.good_sequence_properties y') :
    S.good_sequence_properties (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, hρ⟩ := h.range
  obtain ⟨ρ', extend_indexed_option, h_one_le_rho⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add h_one_le_rho).add (const_is_O_j_pow_one_tenth R _)
  have error_term_def := (f_sq_is_small_o_lam_sq_times_J S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    dimension_sum_bound S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((approximation_step_frobenius_approximation_convergence i).weight_dominate (by omega))
      ((extend_indexed_option i).weight_dominate (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.good_sequence_properties fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (approximation_step_frobenius_approximation_convergence i).bounded_additivity_bounded_step_function_properties (extend_indexed_option i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add h_one_le_rho
    · simpa only [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add error_term_def.isBigO)
      exact (Real.norm_of_nonneg (S.d.depth_nonnegative (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.ht_well_defined_and_nonneg.1.add h'.ht_well_defined_and_nonneg.1).add error_term_def.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.ht_well_defined_and_nonneg.1 lim ((d_positive S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem homogeneous_eval_membership_relation.box (h : S.homogeneous_eval_membership_relation y x) (h' : S.homogeneous_eval_membership_relation y' z) :
    S.homogeneous_eval_membership_relation (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨h_obtain, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := ultraproduct_metric_quotient.ultrametric_quotient_add_lift (⟨y, b⟩ : S.main_hypothesis_structure_main_estimates_and_descent_3) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(good_sequence_properties.box adm h_obtain).1, hw, sum⟩, (good_sequence_properties.box adm h_obtain).2⟩
theorem homogeneous_eval_membership_relation.smul (h : S.homogeneous_eval_membership_relation y x) (t : ℝ≥0) : ∃ y', S.homogeneous_eval_membership_relation y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ρ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD of_target approximation_step_frobenius_approximation_convergence using fun i => kernel_eq_image_pi_smul S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    asymptotically_close_of_bound (.of_forall fun i => (dist_comm _ _).trans_le (of_target i))
  have h_obtain : S.good_sequence_properties y' :=
    ⟨fin, ⟨_, fun i => approximation_step_frobenius_approximation_convergence i _ (hy i), nat_ceil_shift_is_O_j_pow_one_tenth (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      little_o_preserved_by_close_approximation_witness_weighted_valuation_2 (by simpa only [step_function_structure_entropy_decomposition_determinant.mass_smul] using adm.mean.const_mul_left t) e, good_sequence_properties.d_bound_big_o_lambda_sq_times_J adm fin hD⟩
  exact ⟨y', main_hypothesis_structure_main_estimates_and_descent_3.rep (ultraproduct_metric_quotient.scalar_multiply_sequence t ⟨y, b⟩) h_obtain e, good_sequence_properties.ht_monotone_in_diameter adm h_obtain hD, of_target, approximation_step_frobenius_approximation_convergence⟩
theorem homogeneous_eval_membership_relation.map_scalar_mult (h : S.homogeneous_eval_membership_relation y x) (g : ideal_saturation_main_theorems) :
    S.homogeneous_eval_membership_relation (fun i => g i • y i) (S.limit_scalar_mult g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.degree_invariant_under_torsor (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).map_scalar_mult _, ⟨ρ, fun i => group_action_preserves_predicate (hy i) _, hρ⟩, ?_, ?_⟩, _, S.limit_scalar_mult_commutes g ⟨y, b⟩⟩, ?_⟩
  · simpa only [admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, admissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem homogeneous_eval_membership_relation.is_unit_dilation (h : S.homogeneous_eval_membership_relation y x) (a : ℝ≥0) : ∃ y', S.homogeneous_eval_membership_relation y' (S.limit_2 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).is_unit_dilation (a * S.lam i)).shift_by_neg_mean) ≤ 3) ∧
    ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD of_target approximation_step_frobenius_approximation_convergence using fun i => approximate_scaled_projection S.d (adm.fin i) (hy i) (a * S.lam i)
  have extend_indexed_option : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using approximation_step_frobenius_approximation_convergence i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).is_unit_dilation (a * S.lam i)).shift_by_neg_mean (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    asymptotically_close_of_bound (.of_forall fun i => (dist_comm _ _).trans_le (of_target i))
  have h_obtain : S.good_sequence_properties y' :=
    ⟨fin, ⟨_, extend_indexed_option, nat_ceil_shift_is_O_j_pow_one_tenth (fun i => by positivity) ((lam_is_O_j_pow_one_tenth S).const_mul_left _) 0⟩,
      little_o_preserved_by_close_approximation_witness_weighted_valuation_2 (by simpa only [step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps (sub_unit_has_trivial_valuation S.A)] using isLittleO_zero _ _) e,
      good_sequence_properties.d_bound_big_o_lambda_sq_times_J adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ good_sequence_properties.ht_monotone_in_diameter adm h_obtain hD', fun i => (of_target i).trans (by norm_num), extend_indexed_option⟩
  rw [S.limit_commutes a ⟨y, b⟩]
  exact main_hypothesis_structure_main_estimates_and_descent_3.rep _ h_obtain e

theorem specialized_witness_weighted_valuation_3.chain_from_atTop_convergence {a} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) : x ∈ S.chain_and_tails_property :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem specialized_witness_weighted_valuation_3.mono {a a'} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (ha : a ≤ a') : x ∈ S.specialized_witness_weighted_valuation_3 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.weight_dominate (Nat.ceil_mono (by gcongr))⟩
theorem specialized_witness_weighted_valuation_3.smul {a} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (t : ℝ≥0) : t • x ∈ S.specialized_witness_weighted_valuation_3 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', aeval_support_subset_expansion, -, -, approximation_step_frobenius_approximation_convergence⟩ := homogeneous_eval_membership_relation.smul rep t
  obtain ⟨ρ, hy', -⟩ := aeval_support_subset_expansion.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).is_unit_dilation (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine asymptotically_close_of_bound (c := t + 2) (hy.mono fun i hi => ?_)
    have move := evaluation_lipschitz_bound_asymptotic_bounds_and_scaling (sub_unit_has_trivial_valuation S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [scale_by_idempotent (approximation_step_frobenius_approximation_convergence i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (aeval_support_subset_expansion.1.fin i).is_unit_dilation (n i)
  have extend_indexed_option := fun i => scaling_preserves_membership_asymptotic_bounds_and_scaling (hy' i) (n i)
  refine ⟨fun i => (y' i).is_unit_dilation (n i), aeval_support_subset_expansion.approximable_implies_cauchy ⟨fin, ⟨n, extend_indexed_option, ?_⟩, little_o_preserved_by_close_approximation_witness_weighted_valuation_2 aeval_support_subset_expansion.1.mean e, ?_⟩ e,
    .of_forall extend_indexed_option⟩
  · exact nat_ceil_shift_is_O_j_pow_one_tenth (fun i => by positivity) ((lam_is_O_j_pow_one_tenth S).const_mul_left _) 0
  · exact good_sequence_properties.d_bound_big_o_lambda_sq_times_J aeval_support_subset_expansion.1 fin fun i => (S.d.distance_nonnegative_scaling_bound (aeval_support_subset_expansion.1.fin i) _).trans_eq (one_mul _).symm
private theorem specialized_witness_weighted_valuation_3.box {a a'} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (h' : z ∈ S.specialized_witness_weighted_valuation_3 a') : x ⊞₂ z ∈ S.specialized_witness_weighted_valuation_3 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', aeval_support_subset_expansion, hy'⟩ := h'
  refine ⟨_, (homogeneous_eval_membership_relation.box rep aeval_support_subset_expansion).1, ?_⟩
  filter_upwards [hy, hy', lam_at_least_1 S] with i hi hi' h₁
  refine (hi.bounded_additivity_bounded_step_function_properties hi').weight_dominate (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem specialized_witness_weighted_valuation_3.map_scalar_mult {a} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (g : ideal_saturation_main_theorems) : S.limit_scalar_mult g x ∈ S.specialized_witness_weighted_valuation_3 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (homogeneous_eval_membership_relation.map_scalar_mult rep g).1, hy.mono fun i hi => group_action_preserves_predicate hi (g i)⟩
private theorem homogeneous_eval_membership_relation.scaled_rep_in_bounded_set (h : S.homogeneous_eval_membership_relation y x) (a : ℝ≥0) : S.limit_2 a x ∈ S.specialized_witness_weighted_valuation_3 (2 * a) := by
  obtain ⟨y', rep, -, -, approximation_step_frobenius_approximation_convergence⟩ := h.is_unit_dilation a
  exact ⟨y', rep, .of_forall approximation_step_frobenius_approximation_convergence⟩
theorem homogeneous_eval_membership_relation.chain_from_atTop_convergence (h : S.homogeneous_eval_membership_relation y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).is_unit_dilation (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.chain_and_tails_property := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.limit_2 a x, Set.mem_iUnion.2 ⟨_, h.scaled_rep_in_bounded_set a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendsto_evaluation_at_limit.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.limit_commutes a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (main_hypothesis_structure_main_estimates_and_descent_3.distance_tendsto _ _) bound ?_
  filter_upwards [ha, lam_at_least_1 S] with i hi h₁
  have triangular_map := dist_triangle (y i) (y i).shift_by_neg_mean ((y i).is_unit_dilation (a * S.lam i)).shift_by_neg_mean
  have short := step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (sub_unit_has_trivial_valuation S.A) (y i) ((y i).is_unit_dilation (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (triangular_map.trans (by linarith)) (Nat.cast_nonneg _)
private theorem continuous_map_preserves_unbounded {f : S.weighted_l1_ball → S.weighted_l1_ball} (hf : Continuous f) (rep : ∀ y x, S.homogeneous_eval_membership_relation y x → ∃ y', S.homogeneous_eval_membership_relation y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.specialized_witness_weighted_valuation_3 a, ∃ a', f x ∈ S.specialized_witness_weighted_valuation_3 a') : ∀ x ∈ S.chain_and_tails_property, f x ∈ S.chain_and_tails_property := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem zero_in_unbounded : (0 : S.weighted_l1_ball) ∈ S.chain_and_tails_property :=
  specialized_witness_weighted_valuation_3.chain_from_atTop_convergence (a := 0) ⟨_, zero_converges_to_zero, .of_forall fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2.weight_dominate (Nat.zero_le _)⟩
theorem unbounded_set_smul_closed (t : ℝ≥0) : ∀ x ∈ S.chain_and_tails_property, t • x ∈ S.chain_and_tails_property :=
  continuous_map_preserves_unbounded (LipschitzWith.of_dist_le_mul fun x z => (normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, specialized_witness_weighted_valuation_3.smul h t⟩
theorem unbounded_set_add_closed : ∀ x ∈ S.chain_and_tails_property, ∀ z ∈ S.chain_and_tails_property, x ⊞₂ z ∈ S.chain_and_tails_property := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (homogeneous_eval_membership_relation.box hy hy').1⟩, map_mem_closure₂ infop_continuous hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, specialized_witness_weighted_valuation_3.box ha ha'⟩
theorem unbounded_set_shift_closed (g : ideal_saturation_main_theorems) : ∀ x ∈ S.chain_and_tails_property, S.limit_scalar_mult g x ∈ S.chain_and_tails_property :=
  continuous_map_preserves_unbounded (S.limit_scalar_mult_lipschitz g).continuous (fun _ _ h => ⟨_, (h.map_scalar_mult g).1⟩) fun a _ h => ⟨a, specialized_witness_weighted_valuation_3.map_scalar_mult h g⟩
theorem scaled_rep_in_bounded_set (a : ℝ≥0) : ∀ x ∈ S.chain_and_tails_property, S.limit_2 a x ∈ S.specialized_witness_weighted_valuation_3 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => homogeneous_eval_membership_relation.scaled_rep_in_bounded_set hy a
theorem shift_by_one_is_identity (x : S.weighted_l1_ball) : S.limit_scalar_mult 1 x = x := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  exact (S.limit_scalar_mult_commutes 1 p).trans (ultraproduct_metric_quotient.eventually_eq_implies_mk_eq (.of_forall fun i => one_smul _ (p.val i)))
theorem group_action_composition_witness_weighted_valuation (g h : ideal_saturation_main_theorems) (x : S.weighted_l1_ball) : S.limit_scalar_mult (g * h) x = S.limit_scalar_mult g (S.limit_scalar_mult h x) := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  rw [S.limit_scalar_mult_commutes, S.limit_scalar_mult_commutes, S.limit_scalar_mult_commutes]
  exact ultraproduct_metric_quotient.eventually_eq_implies_mk_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem action_preserves_addition_witness_weighted_valuation (g : ideal_saturation_main_theorems) (x z : S.weighted_l1_ball) : S.limit_scalar_mult g (x ⊞₂ z) = S.limit_scalar_mult g x ⊞₂ S.limit_scalar_mult g z := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective z
  obtain ⟨w, hw, sum⟩ := ultraproduct_metric_quotient.ultrametric_quotient_add_lift p q
  obtain ⟨w', hw', sum'⟩ := ultraproduct_metric_quotient.ultrametric_quotient_add_lift (main_hypothesis_structure_main_estimates_and_descent_3.map_scalar_mult g p) (main_hypothesis_structure_main_estimates_and_descent_3.map_scalar_mult g q)
  rw [sum, S.limit_scalar_mult_commutes, S.limit_scalar_mult_commutes, S.limit_scalar_mult_commutes, sum']
  refine ultraproduct_metric_quotient.eventually_eq_implies_mk_eq (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action (g i) _ _)
theorem action_preserves_smul (g : ideal_saturation_main_theorems) (t : ℝ≥0) (x : S.weighted_l1_ball) : S.limit_scalar_mult g (t • x) = t • S.limit_scalar_mult g x := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  rw [ultraproduct_metric_quotient.smul_mk_commutes, S.limit_scalar_mult_commutes, S.limit_scalar_mult_commutes, ultraproduct_metric_quotient.smul_mk_commutes]
  exact ultraproduct_metric_quotient.eventually_eq_implies_mk_eq (.of_forall fun i => S.A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul (g i) t (p.val i))
theorem action_preserves_inner_product_witness_weighted_valuation (g : ideal_saturation_main_theorems) (x z : S.weighted_l1_ball) : normed_smul_metric_space.inner_product_form (S.limit_scalar_mult g x) (S.limit_scalar_mult g z) = normed_smul_metric_space.inner_product_form x z := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective z
  rw [S.limit_scalar_mult_commutes, S.limit_scalar_mult_commutes]
  refine tendsto_nhds_unique (ultraproduct_metric_quotient.inner_product_tendsto _ _) ((ultraproduct_metric_quotient.inner_product_tendsto p q).congr fun i => ?_)
  exact congrArg _ (S.A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_distance_admissible_group_action (g i) (p.val i) (q.val i)).symm
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
