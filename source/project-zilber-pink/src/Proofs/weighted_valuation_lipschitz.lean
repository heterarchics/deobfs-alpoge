module

public import Proofs.separation_quotient_norm
public import Proofs.prime_density_filter
import Proofs.step_function_lipschitz_2
import Proofs.asymptotic_big_o_bounds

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
abbrev structure_lt_m := entropy_decomposition_determinant.measure_minkowski_constructions.structure_lt_m S.d R S.lam
abbrev specialized_witness_weighted_valuation_3 := entropy_decomposition_determinant.measure_minkowski_constructions.specialized_witness_weighted_valuation_3 S.d R S.lam
abbrev chain_and_tails_property := entropy_decomposition_determinant.measure_minkowski_constructions.chain_and_tails_property S.d R S.lam
abbrev scaled_metric := entropy_decomposition_determinant.measure_minkowski_constructions.scaled_metric S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := ultrafilter_limit_ennreal R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem scalar_multiplication_lipschitz (g : ideal_saturation_main_theorems) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y := by
  exact (isometry_smul _ (g i)).lipschitzWith
theorem action_fixes_zero (g : ideal_saturation_main_theorems) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by simp [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_fixes_zero]⟩
def asymptotic_lipschitz_map (g : ideal_saturation_main_theorems) : S.weighted_l1_ball → S.weighted_l1_ball :=
  (ultraproduct_metric_quotient.exists_lifted_phi (fun i y => g i • y) 1 (S.scalar_multiplication_lipschitz g) (S.action_fixes_zero g)).choose
theorem clamp_operator_lipschitz (a : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 fun y : S.A.M.F => (y.is_rat_trunc (a * S.lam i)).is_rat_of := by
  exact .of_dist_le_mul fun x y =>
    (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (sub_unit_trivial S.A) _ _).trans ((step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (a * S.lam i)).dist_le_mul x y)
theorem step_of_zero_is_zero (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).is_rat_trunc (a * S.lam i)).is_rat_of) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by rw [asymptotic_bounds_and_scaling.step_of_zero_is_zero, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps, dist_self, mul_zero]⟩
def limit_2 (a : ℝ≥0) : S.weighted_l1_ball → S.weighted_l1_ball :=
  (ultraproduct_metric_quotient.exists_lifted_phi (fun i y => (y.is_rat_trunc (a * S.lam i)).is_rat_of) 1 (S.clamp_operator_lipschitz a) (S.step_of_zero_is_zero a)).choose

private abbrev main_hypothesis_bundle_derivation_property_equivalence := ultrafilter_bounded_data R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem asymptotic_map_is_lipschitz (g : ideal_saturation_main_theorems) : LipschitzWith 1 (S.asymptotic_lipschitz_map g) := by
  exact (ultraproduct_metric_quotient.exists_lifted_phi _ 1 (S.scalar_multiplication_lipschitz g) (S.action_fixes_zero g)).choose_spec.1
private def main_hypothesis_bundle_derivation_property_equivalence.map {S : mirror_pair_structure R} (f : ℕ → S.A.M.F → S.A.M.F) (minimizer_stability : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.main_hypothesis_bundle_derivation_property_equivalence) : S.main_hypothesis_bundle_derivation_property_equivalence :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (minimizer_stability i).dist_le_mul (p.val i) 0)
      (abs_nonneg _)) hi⟩
private def main_hypothesis_bundle_derivation_property_equivalence.map_submodule_by_linear {S : mirror_pair_structure R} (g : ideal_saturation_main_theorems) : S.main_hypothesis_bundle_derivation_property_equivalence → S.main_hypothesis_bundle_derivation_property_equivalence :=
  main_hypothesis_bundle_derivation_property_equivalence.map (fun i y => g i • y) (S.scalar_multiplication_lipschitz g) fun i => S.A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero (g i)
private def main_hypothesis_bundle_derivation_property_equivalence.is_rat_trunc {S : mirror_pair_structure R} (a : ℝ≥0) : S.main_hypothesis_bundle_derivation_property_equivalence → S.main_hypothesis_bundle_derivation_property_equivalence :=
  main_hypothesis_bundle_derivation_property_equivalence.map (fun i y => (y.is_rat_trunc (a * S.lam i)).is_rat_of) (S.clamp_operator_lipschitz a) fun i => by
    rw [asymptotic_bounds_and_scaling.step_of_zero_is_zero, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps]

private theorem quotient_map_commutes_with_group_action (g : ideal_saturation_main_theorems) (p : S.main_hypothesis_bundle_derivation_property_equivalence) : S.asymptotic_lipschitz_map g (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.map_submodule_by_linear g) := by
  exact (ultraproduct_metric_quotient.exists_lifted_phi _ 1 (S.scalar_multiplication_lipschitz g) (S.action_fixes_zero g)).choose_spec.2 p _ fun _ => rfl
private theorem quotient_map_commutes_with_scaling (a : ℝ≥0) (p : S.main_hypothesis_bundle_derivation_property_equivalence) : S.limit_2 a (ultraproduct_metric_quotient.mk p) = ultraproduct_metric_quotient.mk (p.is_rat_trunc a) := by
  exact (ultraproduct_metric_quotient.exists_lifted_phi _ 1 (S.clamp_operator_lipschitz a) (S.step_of_zero_is_zero a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.weighted_l1_ball} {y y' : ℕ → S.A.M.F}
private theorem main_hypothesis_bundle_derivation_property_equivalence.lift_distance_convergence (p q : S.main_hypothesis_bundle_derivation_property_equivalence) :
    Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (ultraproduct_metric_quotient.mk p) (ultraproduct_metric_quotient.mk q))) := by
  exact (ultraproduct_metric_quotient.lift_distance_convergence p q).congr fun i => abs_inv_mul_eq_div S i _
private theorem main_hypothesis_bundle_derivation_property_equivalence.rep (p : S.main_hypothesis_bundle_derivation_property_equivalence) (h : S.good_sequence_properties y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    S.structure_lt_m y (ultraproduct_metric_quotient.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, ultraproduct_metric_quotient.eq_iff_tendsto_zero.2 (e.congr fun i => (abs_inv_mul_eq_div S i _).symm)⟩
  filter_upwards [hC, e.eventually (Iic_mem_nhds one_pos)] with i h₁ h₂
  rw [abs_inv_mul_eq_div] at h₁ ⊢
  have := div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i))
    (Nat.cast_nonneg (S.lam i))
  rw [add_div] at this
  linarith
private theorem little_o_preserved_by_close_approximation_witness_weighted_valuation_3 (h : (fun i => (y i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine (h.add (ratio_tendsto_zero_implies_little_o S (squeeze_zero_norm (fun i => ?_) e))).congr_left
    fun i => add_sub_cancel _ _
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.abs_val_le_dist (sub_unit_trivial S.A) _ _) (Nat.cast_nonneg _)
private theorem approx_eq_implies {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  exact bounded_over_lam_tendsto_zero S (h.mono fun i hi => by rwa [abs_of_nonneg dist_nonneg])
private theorem ceiling_c_lambda_big_O_root_J (c : ℝ≥0) :
    (fun i => ((⌈(c : ℝ) * S.lam i⌉₊ : ℕ) : ℝ)) =O[(R.U : Filter ℕ)]
      fun i => R.J i ^ (1 / 10 : ℝ) := by
  simpa using ceil_plus_const_big_o_J_pow_one_tenth (fun i => by positivity) ((lam_big_o_J_pow_one_tenth S).const_mul_left _) 0
private theorem good_sequence_properties.dimension_big_o_bound (h : S.good_sequence_properties y) (fin : ∀ i, S.A.finite_step_range_condition (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  exact (IsBigO.of_norm_le fun i => by
    rw [Real.norm_of_nonneg (S.d.D_nonneg_witness_weighted_valuation (fin i))]; exact le i).trans (h.height.const_mul_left t)
theorem structure_lt_m.lift_distance_convergence (h : S.structure_lt_m y x) (h' : S.structure_lt_m y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact main_hypothesis_bundle_derivation_property_equivalence.lift_distance_convergence ⟨y, hy⟩ ⟨y', hy'⟩
theorem structure_lt_m.binary_op_continuous (h : S.structure_lt_m y x) (h' : S.structure_lt_m y' z) :
    Tendsto (fun i => normed_smul_metric_space.fin_sum_inclusion (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 (normed_smul_metric_space.fin_sum_inclusion x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact (ultraproduct_metric_quotient.binary_op_continuous (⟨y, hy⟩ : S.main_hypothesis_bundle_derivation_property_equivalence) ⟨y', hy'⟩).congr fun i => by ring
theorem structure_lt_m.tendsto_norm_smul_seq (h : S.structure_lt_m y x) :
    Tendsto (fun i => normed_smul_metric_space.p_adic_norm_formula (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.p_adic_norm_formula x)) ∧
    Tendsto (fun i => normed_smul_metric_space.p_adic_norm_formula (y i).is_rat_of / S.lam i) (R.U : Filter ℕ) (𝓝 (normed_smul_metric_space.p_adic_norm_formula x)) ∧
    Tendsto (fun i => dist (y i) (y i).is_rat_of / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨ha, hy, rfl⟩ := h
  have n₁ := (ultraproduct_metric_quotient.tendsto_norm_smul_seq (⟨y, hy⟩ : S.main_hypothesis_bundle_derivation_property_equivalence)).congr
    (f₂ := fun i => normed_smul_metric_space.p_adic_norm_formula (y i) / S.lam i) fun i => abs_inv_mul_eq_div S i _
  have n₃ : Tendsto (fun i => dist (y i) (y i).is_rat_of / S.lam i) R.U (𝓝 0) := by
    simpa [asymptotic_bounds_and_scaling.dist_eq_abs_val (sub_unit_trivial S.A), abs_div] using
      ha.mean.tendsto_div_nhds_zero.abs
  refine ⟨n₁, n₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) n₃), n₃⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
theorem good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg (h : S.good_sequence_properties y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧
      0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := big_o_ratio_bounded S h.height
  have t := tendsto_to_supremum R.U hC
  refine ⟨t, ge_of_tendsto t ?_⟩
  filter_upwards [lam_sq_times_j_positive S] with i hi
  exact div_nonneg (S.d.D_nonneg_witness_weighted_valuation (h.fin i)) hi.le
theorem good_sequence_properties.tov_nonempty (h : S.good_sequence_properties y)
    (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), normed_smul_metric_space.p_adic_norm_formula (y i) ≤ C * S.lam i) :
    ∃ x, S.structure_lt_m y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨ultraproduct_metric_quotient.mk ⟨y, C, ?_⟩, h, _, rfl⟩
  filter_upwards [hC, lam_ge_one_parameter_bounds_inequalities S] with i hi hl
  rw [abs_inv_mul_eq_div, div_le_iff₀ (by linarith)]
  exact hi
theorem structure_lt_m.bounded_of_approximable (h : S.structure_lt_m y x) (h' : S.good_sequence_properties y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.structure_lt_m y' x := by
  obtain ⟨-, hy, rfl⟩ := h
  exact main_hypothesis_bundle_derivation_property_equivalence.rep ⟨y, hy⟩ h' e
theorem modification_to_admissible (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.good_sequence_properties y' ∧ (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  obtain ⟨y', k, e⟩ : ∃ y' : ℕ → S.A.M.F, (∀ i, S.A.finite_step_range_condition (y' i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i)) ∧
      y' =ᶠ[(R.U : Filter ℕ)] y :=
    ⟨fun i => if S.A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) then y i else 0, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, ⟨.integrable_zero_2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2.Le_antitone (Nat.zero_le _)⟩], h.mono fun i hi => ite_eq_left hi⟩
  exact ⟨y', ⟨fun i => (k i).1, ⟨ρ, fun i => (k i).2, hρ⟩,
    hm.congr' (e.fun_comp step_function_structure_entropy_decomposition_determinant.step_mean).symm .rfl,
    hD.congr' (e.fun_comp S.d.D).symm .rfl⟩, fun i => (k i).2, e⟩
private theorem good_sequence_properties.weight_entry_bound (h : S.good_sequence_properties y) (h' : S.good_sequence_properties y') {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := by
  refine le_of_tendsto_of_tendsto (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg h').1 ((good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg h).1.const_mul t) ?_
  filter_upwards [lam_sq_times_j_positive S] with i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem zero_is_approximable_witness_weighted_valuation : S.structure_lt_m (fun _ => 0) 0 := by
  refine ⟨⟨fun _ => .integrable_zero_2, ⟨fun _ => 0, fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2, ?_⟩, ?_, ?_⟩, _, ultraproduct_metric_quotient.zero_eq_const_zero⟩
  · simp only [Nat.cast_zero]; exact isBigO_zero _ _
  · simp only [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]; exact isLittleO_zero _ _
  · simp only [entropy_structure.D_zero]; exact isBigO_zero _ _
private theorem good_sequence_properties.box (h : S.good_sequence_properties y) (h' : S.good_sequence_properties y') :
    S.good_sequence_properties (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, hρ, h_valuation_5⟩ := h.range
  obtain ⟨ρ', h_one_le_rho_2, rho_in_o_prime⟩ := h'.range
  have box (i : ℕ) := degree_addition_bound S.d S.hA.nonneg S.hA.box (r := ρ i + ρ' i + 1) (by omega)
    (h.fin i) (h'.fin i) ((hρ i).Le_antitone (by omega)) ((h_one_le_rho_2 i).Le_antitone (by omega))
  have m := (f_sq_little_o_lam_sq_times_J S (f := fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ))
    (by simpa using (h_valuation_5.add rho_in_o_prime).add (constant_big_o_J_pow_one_tenth R 1))).const_mul_left (2 * S.c₀)
  have adm : S.good_sequence_properties (fun i => y i ⊞₂ y' i) := ⟨fun i => (h.fin i).box (h'.fin i),
    ⟨_, fun i => (hρ i).box (h_one_le_rho_2 i), by push_cast; exact h_valuation_5.add rho_in_o_prime⟩,
    by simpa only [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v] using h.mean.add h'.mean,
    (IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (S.d.D_nonneg_witness_weighted_valuation ((h.fin i).box (h'.fin i)))]
      exact box i).trans ((h.height.add h'.height).add m.isBigO)⟩
  refine ⟨adm, (le_of_tendsto_of_tendsto (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg adm).1 (((good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg h).1.add
    (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg h').1).add m.tendsto_div_nhds_zero) ?_).trans_eq (add_zero _)⟩
  filter_upwards [lam_sq_times_j_positive S] with i hi
  exact (div_le_div_of_nonneg_right (box i) hi.le).trans_eq (by ring)
theorem structure_lt_m.box (h : S.structure_lt_m y x) (h' : S.structure_lt_m y' z) :
    S.structure_lt_m (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ha', hy', rfl⟩ := h'
  have hb := good_sequence_properties.box ha ha'
  obtain ⟨⟨w, bound_n_H⟩, hw, e⟩ := ultraproduct_metric_quotient.add_lifts_to_ultraproduct (⟨y, hy⟩ : S.main_hypothesis_bundle_derivation_property_equivalence) ⟨y', hy'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext hw
  exact ⟨⟨hb.1, bound_n_H, e⟩, hb.2⟩
theorem structure_lt_m.smul (h : S.structure_lt_m y x) (t : ℝ≥0) : ∃ y', S.structure_lt_m y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ρ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨ha, hy, rfl⟩ := h
  choose y' fin le Z_satisfies_relation scaled_ker_projection using fun i => scaling_approximation_existence S.d (ha.fin i) t
  obtain ⟨ρ, hρ, h_valuation_5⟩ := ha.range
  have e := approx_eq_implies (y := fun i => t • y i) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (Z_satisfies_relation i))
  have adm : S.good_sequence_properties y' := ⟨fin, ⟨_, fun i => scaled_ker_projection i _ (hρ i),
      ceil_plus_const_big_o_J_pow_one_tenth (fun i => by positivity) (h_valuation_5.const_mul_left _) 1⟩,
    little_o_preserved_by_close_approximation_witness_weighted_valuation_3 (by simpa only [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition] using ha.mean.const_mul_left (t : ℝ)) e,
    good_sequence_properties.dimension_big_o_bound ha fin le⟩
  refine ⟨y', ?_, good_sequence_properties.weight_entry_bound ha adm le, Z_satisfies_relation, scaled_ker_projection⟩
  exact main_hypothesis_bundle_derivation_property_equivalence.rep (ultraproduct_metric_quotient.scalar_multiply_sequence t ⟨y, hy⟩) adm e
theorem structure_lt_m.map_submodule_by_linear (h : S.structure_lt_m y x) (g : ideal_saturation_main_theorems) :
    S.structure_lt_m (fun i => g i • y i) (S.asymptotic_lipschitz_map g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, h_valuation_5⟩ := ha.range
  have hD i : S.d.D (g i • y i) = S.d.D (y i) := S.d.degree_invariant_under_torsor (g i) (ha.fin i)
  have adm : S.good_sequence_properties (fun i => g i • y i) :=
    ⟨fun i => (ha.fin i).map_submodule_by_linear (g i), ⟨ρ, fun i => group_action_preserves_bounded (hρ i) (g i), h_valuation_5⟩,
      ha.mean.congr_left fun i => (S.A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2 (g i) (y i)).symm,
      ha.height.congr_left fun i => (hD i).symm⟩
  exact ⟨⟨adm, _, S.quotient_map_commutes_with_group_action g ⟨y, hy⟩⟩, by simp only [mirror_pair_structure.ht, hD]⟩
theorem structure_lt_m.is_rat_trunc (h : S.structure_lt_m y x) (a : ℝ≥0) : ∃ y', S.structure_lt_m y' (S.limit_2 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).is_rat_trunc (a * S.lam i)).is_rat_of) ≤ 3) ∧
    ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, -⟩ := ha.range
  choose y' fin le Z_satisfies_relation scaled_ker_projection using fun i => approximation_existence_step_refinement_convolution_3 S.d (ha.fin i) (hρ i) (a * S.lam i)
  have option_extension i : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
    convert scaled_ker_projection i using 2; push_cast; ring
  have e := approx_eq_implies (y := fun i => ((y i).is_rat_trunc (a * S.lam i)).is_rat_of) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (Z_satisfies_relation i))
  have r_le_f_r i : S.d.D (y' i) ≤ 1 * S.d.D (y i) := by rw [one_mul]; exact le i
  have adm : S.good_sequence_properties y' := ⟨fin, ⟨_, option_extension, ceiling_c_lambda_big_O_root_J (2 * a)⟩, little_o_preserved_by_close_approximation_witness_weighted_valuation_3 (by
    simp only [step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (sub_unit_trivial S.A)]; exact isLittleO_zero _ _) e,
    good_sequence_properties.dimension_big_o_bound ha fin r_le_f_r⟩
  refine ⟨y', ?_, by simpa using good_sequence_properties.weight_entry_bound ha adm r_le_f_r, fun i => (Z_satisfies_relation i).trans (by norm_num), option_extension⟩
  rw [S.quotient_map_commutes_with_scaling]
  exact main_hypothesis_bundle_derivation_property_equivalence.rep (main_hypothesis_bundle_derivation_property_equivalence.is_rat_trunc a ⟨y, hy⟩) adm e
theorem specialized_witness_weighted_valuation_3.to_witness {a} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) : x ∈ S.chain_and_tails_property := by
  exact ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem specialized_witness_weighted_valuation_3.mono {a a'} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (ha : a ≤ a') : x ∈ S.specialized_witness_weighted_valuation_3 a' := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨y, hy, hl.mono fun i hi => hi.Le_antitone (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)))⟩
theorem specialized_witness_weighted_valuation_3.smul {a} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (t : ℝ≥0) : t • x ∈ S.specialized_witness_weighted_valuation_3 (t * a) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y₁, h₁, -, -, h_is_step_function⟩ := structure_lt_m.smul hy t
  obtain ⟨ρ₁, h_psi_prop_4, -⟩ := h₁.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e := approx_eq_implies (y' := fun i => (y₁ i).is_rat_trunc (n i)) (c := t + 2) (by
    filter_upwards [hl] with i hi
    set c := ⌈(a : ℝ) * S.lam i⌉₊
    have := step_lipschitz_in_parameter (sub_unit_trivial S.A) (y₁ i) (⌈(t : ℝ) * c⌉₊ + 1 : ℕ) (n i)
    rw [asymptotic_bounds_and_scaling.norm_bound_idempotent (h_is_step_function i _ hi)] at this
    have c₁ : (c : ℝ) < a * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    have c₂ : (a : ℝ) * S.lam i ≤ c := Nat.le_ceil _
    have c₃ : ((t * a : ℝ≥0) : ℝ) * S.lam i ≤ n i := Nat.le_ceil _
    have c₄ : (n i : ℝ) < (t * a : ℝ≥0) * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at this c₃ c₄
    refine this.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [Nat.le_ceil ((t : ℝ) * c), t.coe_nonneg,
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ t * c)])
  have h_nonzero_vanishing i : S.A.finite_step_range_condition ((y₁ i).is_rat_trunc (n i)) := (h₁.1.fin i).is_rat_trunc _
  exact ⟨_, structure_lt_m.bounded_of_approximable h₁ ⟨h_nonzero_vanishing, ⟨n, fun i => step_preserves_bounded (h_psi_prop_4 i) _, ceiling_c_lambda_big_O_root_J (t * a)⟩,
    little_o_preserved_by_close_approximation_witness_weighted_valuation_3 h₁.1.mean e, good_sequence_properties.dimension_big_o_bound h₁.1 h_nonzero_vanishing (t := 1) fun i => by
      rw [one_mul]; exact S.d.distance_nonnegative_scaling_bound (h₁.1.fin i) _⟩ e, .of_forall fun i => step_preserves_bounded (h_psi_prop_4 i) _⟩
private theorem specialized_witness_weighted_valuation_3.box {a a'} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (h' : z ∈ S.specialized_witness_weighted_valuation_3 a') :
    x ⊞₂ z ∈ S.specialized_witness_weighted_valuation_3 (a + a' + 2) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y', hy', hl'⟩ := h'
  refine ⟨_, (structure_lt_m.box hy hy').1, ?_⟩
  filter_upwards [hl, hl', lam_ge_one_parameter_bounds_inequalities S] with i h₁ h₂ h₃
  refine (h₁.box h₂).Le_antitone ((Nat.cast_le (α := ℝ)).1 ?_)
  have := Nat.le_ceil (((a + a' + 2 : ℝ≥0) : ℝ) * S.lam i)
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * S.lam i),
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a' * S.lam i)]
private theorem specialized_witness_weighted_valuation_3.map_submodule_by_linear {a} (h : x ∈ S.specialized_witness_weighted_valuation_3 a) (g : ideal_saturation_main_theorems) : S.asymptotic_lipschitz_map g x ∈ S.specialized_witness_weighted_valuation_3 a := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨_, (structure_lt_m.map_submodule_by_linear hy g).1, hl.mono fun i hi => group_action_preserves_bounded hi (g i)⟩
private theorem structure_lt_m.scaled_action_maps_to_scaled_set (h : S.structure_lt_m y x) (a : ℝ≥0) : S.limit_2 a x ∈ S.specialized_witness_weighted_valuation_3 (2 * a) := by
  obtain ⟨y', hy', -, -, scaled_ker_projection⟩ := structure_lt_m.is_rat_trunc h a
  exact ⟨y', hy', .of_forall scaled_ker_projection⟩
theorem structure_lt_m.to_witness (h : S.structure_lt_m y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
      dist (y i) ((y i).is_rat_trunc (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.chain_and_tails_property := by
  have hn := (structure_lt_m.tendsto_norm_smul_seq h).2.2
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 4) (by positivity)
  refine ⟨S.limit_2 a x, Set.mem_iUnion.2 ⟨2 * a, structure_lt_m.scaled_action_maps_to_scaled_set h a⟩, ?_⟩
  obtain ⟨-, hy, rfl⟩ := h
  rw [S.quotient_map_commutes_with_scaling]
  refine (le_of_tendsto_of_tendsto (main_hypothesis_bundle_derivation_property_equivalence.lift_distance_convergence _ _) (hn.add_const (ε / 4)) ?_).trans_lt
    (by linarith)
  filter_upwards [ha, (asymptotic_bounds_and_scaling.lam_tendsto_atTop_asymptotic_bounds_and_scaling S).eventually_gt_atTop 0] with i hi hl
  show dist (y i) ((y i).is_rat_trunc (a * S.lam i)).is_rat_of / S.lam i ≤ _
  rw [div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith [dist_triangle (y i) (y i).is_rat_of ((y i).is_rat_trunc (a * S.lam i)).is_rat_of,
    step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (sub_unit_trivial S.A) (y i) ((y i).is_rat_trunc (a * S.lam i))]
private theorem continuous_map_preserves_target {f : S.weighted_l1_ball → S.weighted_l1_ball} (hf : Continuous f)
    (rep : ∀ y x, S.structure_lt_m y x → ∃ y', S.structure_lt_m y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.specialized_witness_weighted_valuation_3 a, ∃ a', f x ∈ S.specialized_witness_weighted_valuation_3 a') : ∀ x ∈ S.chain_and_tails_property, f x ∈ S.chain_and_tails_property := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, closure_mono ?_ (image_closure_subset_closure_image hf ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
  obtain ⟨a', h'⟩ := bdd a w ha
  exact Set.mem_iUnion.2 ⟨a', h'⟩
variable (S)
theorem zero_in_target : (0 : S.weighted_l1_ball) ∈ S.chain_and_tails_property := by
  exact specialized_witness_weighted_valuation_3.to_witness (a := 0) ⟨fun _ => 0, zero_is_approximable_witness_weighted_valuation, .of_forall fun i => by
    simpa using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2⟩
theorem target_set_smul_closed (t : ℝ≥0) : ∀ x ∈ S.chain_and_tails_property, t • x ∈ S.chain_and_tails_property := by
  exact continuous_map_preserves_target (LipschitzWith.of_dist_le_mul fun x y => (normed_smul_metric_space.dist_smul_nnreal t x y).le).continuous
    (fun _ _ h => (structure_lt_m.smul h t).imp fun _ h => h.1) fun a _ h => ⟨t * a, specialized_witness_weighted_valuation_3.smul h t⟩
theorem binary_op_closed_on_set : ∀ x ∈ S.chain_and_tails_property, ∀ z ∈ S.chain_and_tails_property, x ⊞₂ z ∈ S.chain_and_tails_property := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (structure_lt_m.box hy hy').1⟩,
    map_mem_closure₂ (f := fun a b => a ⊞₂ b) normed_smul_metric_space.op_continuous hx hz ?_⟩
  intro a ha b hb
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨_, specialized_witness_weighted_valuation_3.box hc hc'⟩
theorem group_action_preserves_set_witness_weighted_valuation (g : ideal_saturation_main_theorems) : ∀ x ∈ S.chain_and_tails_property, S.asymptotic_lipschitz_map g x ∈ S.chain_and_tails_property := by
  exact continuous_map_preserves_target (S.asymptotic_map_is_lipschitz g).continuous (fun _ _ h => ⟨_, (structure_lt_m.map_submodule_by_linear h g).1⟩)
    fun a _ h => ⟨a, specialized_witness_weighted_valuation_3.map_submodule_by_linear h g⟩
theorem scaled_action_maps_to_scaled_set (a : ℝ≥0) : ∀ x ∈ S.chain_and_tails_property, S.limit_2 a x ∈ S.specialized_witness_weighted_valuation_3 (2 * a) := by
  rintro x ⟨⟨y, hy⟩, -⟩
  exact structure_lt_m.scaled_action_maps_to_scaled_set hy a
theorem identity_action_is_identity (x : S.weighted_l1_ball) : S.asymptotic_lipschitz_map 1 x = x := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  rw [S.quotient_map_commutes_with_group_action]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (.of_forall fun i => one_smul _ (p.val i))
theorem group_action_composition_witness_weighted_valuation (g h : ideal_saturation_main_theorems) (x : S.weighted_l1_ball) : S.asymptotic_lipschitz_map (g * h) x = S.asymptotic_lipschitz_map g (S.asymptotic_lipschitz_map h x) := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  rw [S.quotient_map_commutes_with_group_action, S.quotient_map_commutes_with_group_action, S.quotient_map_commutes_with_group_action]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem action_distributes_over_binary_op (g : ideal_saturation_main_theorems) (x z : S.weighted_l1_ball) : S.asymptotic_lipschitz_map g (x ⊞₂ z) = S.asymptotic_lipschitz_map g x ⊞₂ S.asymptotic_lipschitz_map g z := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective z
  obtain ⟨w, hw, e⟩ := ultraproduct_metric_quotient.add_lifts_to_ultraproduct p q
  obtain ⟨w', hw', e'⟩ := ultraproduct_metric_quotient.add_lifts_to_ultraproduct (main_hypothesis_bundle_derivation_property_equivalence.map_submodule_by_linear g p) (main_hypothesis_bundle_derivation_property_equivalence.map_submodule_by_linear g q)
  rw [e, S.quotient_map_commutes_with_group_action, S.quotient_map_commutes_with_group_action, S.quotient_map_commutes_with_group_action, e']
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (.of_forall fun i => (congrArg _ (hw i)).trans
    ((S.A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action _ _ _).trans (hw' i).symm))
theorem action_preserves_smul (g : ideal_saturation_main_theorems) (t : ℝ≥0) (x : S.weighted_l1_ball) : S.asymptotic_lipschitz_map g (t • x) = t • S.asymptotic_lipschitz_map g x := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  rw [ultraproduct_metric_quotient.smul_mk_commutes, S.quotient_map_commutes_with_group_action, S.quotient_map_commutes_with_group_action, ultraproduct_metric_quotient.smul_mk_commutes]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (.of_forall fun i => S.A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul (g i) t (p.val i))
theorem action_preserves_pairing_witness_weighted_valuation (g : ideal_saturation_main_theorems) (x z : S.weighted_l1_ball) : normed_smul_metric_space.fin_sum_inclusion (S.asymptotic_lipschitz_map g x) (S.asymptotic_lipschitz_map g z) = normed_smul_metric_space.fin_sum_inclusion x z := by
  obtain ⟨p, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective x
  obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective z
  rw [S.quotient_map_commutes_with_group_action, S.quotient_map_commutes_with_group_action]
  exact tendsto_nhds_unique (ultraproduct_metric_quotient.binary_op_continuous (main_hypothesis_bundle_derivation_property_equivalence.map_submodule_by_linear g p) (main_hypothesis_bundle_derivation_property_equivalence.map_submodule_by_linear g q)) ((ultraproduct_metric_quotient.binary_op_continuous p q).congr
    fun i => congrArg _ (admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3 _ (g i) (p.val i) (q.val i)).symm)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
