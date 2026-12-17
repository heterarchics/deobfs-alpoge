module

public import Proofs.ultraproduct_lattice_hom
public import Proofs.sign_function_integral
import Proofs.step_function_convolution_3
import Proofs.step_function_lipschitz_2
import Proofs.asymptotic_big_o_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L] {T K : L} {x : step_function_structure_entropy_decomposition_determinant L} {c : ℝ}

theorem step_inf_upper_bound (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    fin_sum_inclusion (lift_equiv T) x - fin_sum_inclusion (lift_equiv K) x ≤ c * (val T - val K) := by
  haveI := Fact.mk h
  rw [← val_apply_subtraction K T x, ← show lift_sum_formula (Set.Icc K T) = val T - val K from valued_complete_lattice.interval_val_eq_sub ⊤,
      ← mass_const]
  refine avg_monotone (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [const_step_value ha]
    exact le_top
  · rw [const_step_eq_bot_when_c_lt_a ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = K from sup_eq_right.2
      ((inf_comm _ _).trans_le ((inf_le_inf_left T (x.anti ha.le)).trans hc)))).le
theorem step_inf_lower_bound (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ fin_sum_inclusion (lift_equiv T) x - fin_sum_inclusion (lift_equiv K) x := by
  haveI := Fact.mk h
  rw [← val_apply_subtraction K T x, ← show lift_sum_formula (Set.Icc K T) = val T - val K from valued_complete_lattice.interval_val_eq_sub ⊤,
      ← mass_const]
  refine avg_monotone (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [const_step_value ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = T by
      rw [inf_eq_right.2 (hc.trans (x.anti ha)), sup_eq_left.2 h])).ge
  · rw [const_step_eq_bot_when_c_lt_a ha]
    exact bot_le
private theorem step_inf_monotone (T K : L) {a b : ℝ} (h : b ≤ a) :
    (lift_equiv T).step a ⊓ (lift_equiv K).step b ≤ (lift_equiv (T ⊔ K)).step a ⊓ (lift_equiv (T ⊓ K)).step b := by
  simp only [indicator_step_value]
  split_ifs <;> first
    | (simp; done)
    | linarith
    | exact le_inf (inf_le_left.trans le_sup_left) le_rfl
theorem binary_sup_inf_step_identity (T K : L) : lift_equiv T ⊞₂ lift_equiv K = lift_equiv (T ⊔ K) ⊞₂ lift_equiv (T ⊓ K) := by
  refine convolution_eq_of_step_bound (fun a b => ?_) (by simp only [sup_additivity_of_v, step_mean_eq_val, valued_lattice.val_add_modular,
      le_refl])
  rcases le_total b a with hab | hab
  · exact (step_inf_monotone T K hab).trans (step_inf_le_join_step _ _ a b)
  · simpa only [inf_comm, sup_comm, add_comm] using
      (step_inf_monotone K T hab).trans (step_inf_le_join_step _ _ b a)
theorem step_inf_le_binary_sup_step (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  step_inf_le_join_step x y a b
end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.neighborhood_structure}

theorem opaque_product_equals_one : entropy_decomposition_determinant.lift_sum_formula S.target_type_from_choose_construction = 1 :=
  tendsto_nhds_unique S.choose_sub_module_element.ultraproduct_tendsto (tendsto_const_nhds.congr fun _ => S.A.mass.symm)
private theorem scaled_distance_formula_witness_weighted_valuation (y y' : ℕ → S.A.M.F) (i : ℕ) :
    normed_smul_metric_space.fin_sum_inclusion (S.scaled_sequence y i) (S.scaled_sequence y' i) = normed_smul_metric_space.fin_sum_inclusion (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [scaled_sequence, scaled_sequence, normed_smul_metric_space.bracket_group_invariant, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem step_scaling_formula (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.scaled_sequence y i).step a = (y i).step (a * S.lam i) := by
  rw [scaled_sequence, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < S.lam i).ne')),
    NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem structure_lt_m.scaled_sequence_is_cauchy (h : S.structure_lt_m y x.1) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable R.U (S.scaled_sequence y) := by
  refine step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_approximable fun ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, y', h', hb⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.scaled_sequence y', step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.monotone_bounded_in_class (a + 1) ?_, ?_⟩
  · filter_upwards [hb, asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hi hl
    refine step_function_structure_entropy_decomposition_determinant.bounded_support_step.norm_bound_idempotent ((hi.scaled_component_has.smul ((S.lam i : ℝ≥0)⁻¹)).mono ?_)
    have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
    rw [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [(h.lift_distance_convergence h').eventually_lt_const hd] with i hi
    rw [scaled_sequence, scaled_sequence, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
    linarith
theorem structure_lt_m.scaled_sequence_in_U_and_value_equals_linear_map (h : S.structure_lt_m y x.1) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable R.U (S.scaled_sequence y) ∧ S.choose_sub_module_element.ultralimit (S.scaled_sequence y) = S.pair_shift x := by
  refine ⟨structure_lt_m.scaled_sequence_is_cauchy h, ?_⟩
  have hr := S.rep_satisfies_relation x
  rw [pair_shift, ← dist_eq_zero]
  refine tendsto_nhds_unique (S.choose_sub_module_element.lift_distance_convergence (structure_lt_m.scaled_sequence_is_cauchy h) (structure_lt_m.scaled_sequence_is_cauchy hr)) ?_
  simpa only [scaled_sequence, scaled_sequence, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div,
      dist_self] using h.lift_distance_convergence hr
theorem map_is : isometry_2 S.pair_shift :=
  ⟨fun x z => show _ = normed_smul_metric_space.fin_sum_inclusion x.1 z.1 from tendsto_nhds_unique
    (S.choose_sub_module_element.binary_op_continuous (structure_lt_m.scaled_sequence_is_cauchy (S.rep_satisfies_relation x)) (structure_lt_m.scaled_sequence_is_cauchy (S.rep_satisfies_relation z)))
    (by simpa only [scaled_distance_formula_witness_weighted_valuation] using (S.rep_satisfies_relation x).binary_op_continuous (S.rep_satisfies_relation z))⟩
theorem map_zero_witness_weighted_valuation (x : S.X) : (S.pair_shift x).step_mean = 0 :=
  tendsto_nhds_unique (S.choose_sub_module_element.tendsto_underlying_value (structure_lt_m.scaled_sequence_is_cauchy (S.rep_satisfies_relation x))) (by
    simpa only [scaled_sequence, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div] using
      (S.rep_satisfies_relation x).1.mean.tendsto_div_nhds_zero)
theorem section_construction_injective : Function.Injective S.pair_shift :=
  fun x z e => dist_eq_zero.1 (by rw [← (map_is (S := S)).preserves_distance_isometry_preservation x z, e, dist_self])
private theorem ultraproduct_monotone (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.zmod_char_group_homomorphism T ≤ S.zmod_char_group_homomorphism T' := by
  have e : S.zmod_char_group_homomorphism T = S.zmod_char_group_homomorphism (T ⊓ T') := S.choose_sub_module_element.quotient_congruence (h.mono fun i hi => (inf_eq_left.2
      hi).symm)
  rw [e, S.ultraproduct_map_preserves_inf]
  exact inf_le_right
theorem structure_lt_m.step_upper_bound (h : S.structure_lt_m y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.zmod_char_group_homomorphism (fun i => (y i).step (b i)) ≤ (S.pair_shift x).step β := by
  rw [← (structure_lt_m.scaled_sequence_in_U_and_value_equals_linear_map h).2, S.choose_sub_module_element.ultralimit_step_eq (structure_lt_m.scaled_sequence_in_U_and_value_equals_linear_map h).1]
  refine le_iInf₂ fun c hc => ultraproduct_monotone ?_
  filter_upwards [hb.eventually (lt_mem_nhds (hc.trans_le le)),
    asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hi hl
  rw [step_scaling_formula y hl]
  exact (y i).anti ((lt_div_iff₀ (by linarith)).1 hi).le
theorem structure_lt_m.step_bound_ge_case (h : S.structure_lt_m y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.pair_shift x).step β ≤ S.zmod_char_group_homomorphism fun i => (y i).step (b i) := by
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  rw [← (structure_lt_m.scaled_sequence_in_U_and_value_equals_linear_map h).2, S.choose_sub_module_element.ultralimit_step_eq (structure_lt_m.scaled_sequence_in_U_and_value_equals_linear_map h).1]
  refine (iInf₂_le c h₂).trans (ultraproduct_monotone ?_)
  filter_upwards [hb.eventually (gt_mem_nhds h₁), asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hi hl
  rw [step_scaling_formula y hl]
  exact (y i).anti ((div_lt_iff₀ (by linarith)).1 hi).le
private theorem bounded_degree_condition_witness_weighted_valuation.deg_join_meet_bounded_witness_weighted_valuation_3 (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 4, ?_⟩
  filter_upwards [hC, hC', asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S, asymptotic_bounds_and_scaling.j_at_least_one R] with i h₁ h₂
      h₃ h₄
  have sup := S.d.sup_subspace_bound (h.word i) (h'.word i)
  have : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  norm_num at sup
  nlinarith
theorem bounded_degree_condition_witness_weighted_valuation.height_sup_le_bounded_arithmetic_instances_3 (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : S.bounded_degree_condition_witness_weighted_valuation (T ⊔ T') :=
  let ⟨C, hC⟩ := bounded_degree_condition_witness_weighted_valuation.deg_join_meet_bounded_witness_weighted_valuation_3 h h'
  ⟨fun i => (h.word i).sup (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ ((h.word i).inf (h'.word i))))⟩
theorem bounded_degree_condition_witness_weighted_valuation.good_map_inter (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : S.bounded_degree_condition_witness_weighted_valuation (T ⊓ T') :=
  let ⟨C, hC⟩ := bounded_degree_condition_witness_weighted_valuation.deg_join_meet_bounded_witness_weighted_valuation_3 h h'
  ⟨fun i => (h.word i).inf (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ ((h.word i).sup (h'.word i))))⟩
private theorem bounded_degree_condition_witness_weighted_valuation.deg_bounded_by_lam_J (h : S.bounded_degree_condition_witness_weighted_valuation T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  let ⟨C, hC⟩ := h.deg
  ⟨C, hC.mono fun i hi => abs_le.2 ⟨hi, by linarith [S.d.nonpos _ (h.word i)]⟩⟩
theorem bounded_degree_condition_witness_weighted_valuation.deg_ratio_converges_witness_weighted_valuation_3 (h : S.bounded_degree_condition_witness_weighted_valuation T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.digit_weighted_with_piecewise_gamma T)) := by
  obtain ⟨C, hC⟩ := bounded_degree_condition_witness_weighted_valuation.deg_bounded_by_lam_J h
  refine tendsto_to_supremum R.U (C := C) ?_
  filter_upwards [hC, asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S, asymptotic_bounds_and_scaling.j_at_least_one R] with i h₁ h₂ h₃
  rw [abs_div, abs_of_pos (show (0 : ℝ) < S.lam i * R.J i by nlinarith), div_le_iff₀ (by nlinarith)]
  exact h₁
private theorem sub_unit_property (U : S.A.M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.lift_equiv U) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos U (by simp), step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one U (by simp)⟩
  have e : ∀ z : ℤ, ((⌈a⌉ : ℤ) : ℝ) ≤ z ↔ a ≤ z := fun z => by exact_mod_cast Int.ceil_le
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value, ← Int.cast_zero (R := ℝ), ← Int.cast_one (R := ℝ), e]
private theorem floor_in_Icc (T : S.neighborhood_structure) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * finite_strict_complete_distance.theta_log_map (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) :=
  ⟨by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← finite_strict_complete_distance.val_unfold, ← asymptotic_bounds_and_scaling.sub_unit_trivial S.A]
      exact valued_complete_lattice.val_le_diameter _))⟩
theorem satisfies_witness_weighted_valuation_3 (T : S.neighborhood_structure) (i : ℕ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (S.shifted_scaled_element T i) (S.lam i) := by
  rcases Nat.eq_zero_or_pos (S.lam i) with h0 | hpos
  · simpa [shifted_scaled_element, h0, normed_smul_metric_space.zero_smul'] using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2
  have hl : (0 : ℝ) < S.lam i := by exact_mod_cast hpos
  obtain ⟨s0, s1⟩ := floor_in_Icc T i
  have base := ((sub_unit_property (T i)).smul (S.lam i)).translate_step (-⌊(S.lam i : ℝ) * finite_strict_complete_distance.theta_log_map (T i)⌋)
  simp only [shifted_scaled_element, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by exact_mod_cast hpos.ne' :
    (S.lam i : ℝ≥0) ≠ 0), NNReal.coe_natCast, Int.cast_neg, sub_neg_eq_add] at base ⊢
  refine ⟨base.1, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos _ ?_, step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one _ ?_⟩
  · rw [div_le_iff₀ hl]
    linarith
  · rw [lt_div_iff₀ hl]
    linarith
private theorem degree_of (T : S.neighborhood_structure) (i : ℕ) : S.d.D (S.shifted_scaled_element T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [shifted_scaled_element, S.d.D_smul_eq, S.d.D_of_lifted_sub, NNReal.coe_natCast]
  ring
private theorem bounded_degree_condition_witness_weighted_valuation.satisfies_witness_weighted_valuation_4 (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.good_sequence_properties (S.shifted_scaled_element T) := by
  obtain ⟨C, hC⟩ := bounded_degree_condition_witness_weighted_valuation.deg_bounded_by_lam_J h
  refine ⟨fun i => ((matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.lift_equiv (h.word i)).smul _).translate_step _,
    ⟨S.lam, fun i => satisfies_witness_weighted_valuation_3 T i, asymptotic_bounds_and_scaling.lam_big_o_J_pow_one_tenth S⟩,
    asymptotic_bounds_and_scaling.ratio_tendsto_zero_implies_little_o S
      (asymptotic_bounds_and_scaling.bounded_over_lam_tendsto_zero S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [shifted_scaled_element, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, asymptotic_bounds_and_scaling.sub_unit_trivial,
      finite_strict_complete_distance.val_unfold, NNReal.coe_natCast, mul_one, ← sub_eq_add_neg, ← Int.fract,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, asymptotic_bounds_and_scaling.j_at_least_one R] with i h₁ h₂
    have h_last_bound_4 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
    rw [degree_of, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg h_last_bound_4,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.J i)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ h_last_bound_4]
theorem bounded_degree_condition_witness_weighted_valuation.first_component_of_image (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.structure_lt_m (S.shifted_scaled_element T) (S.definable_x T).1 := by
  obtain ⟨x, hx⟩ := (bounded_degree_condition_witness_weighted_valuation.satisfies_witness_weighted_valuation_4 h).tov_nonempty ⟨1, .of_forall fun i => by
    simpa using (satisfies_witness_weighted_valuation_3 T i).scaled_component_has.ball_bounds (Nat.cast_nonneg _)
      (asymptotic_bounds_and_scaling.sub_unit_trivial S.A).le⟩
  have ex : ∃ x : S.X, S.structure_lt_m (S.shifted_scaled_element T) x.1 :=
    ⟨⟨x, specialized_witness_weighted_valuation_3.to_witness (a := 1) ⟨_, hx, .of_forall fun i => by simpa using satisfies_witness_weighted_valuation_3 T i⟩⟩, hx⟩
  rw [definable_x, dif_pos ex]
  exact ex.choose_spec
theorem bounded_degree_condition_witness_weighted_valuation.ht_of_transformed_equals_neg (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.ht (S.shifted_scaled_element T) = -S.digit_weighted_with_piecewise_gamma T := by
  refine ultrafilter_limit_respects_almost_le ((bounded_degree_condition_witness_weighted_valuation.deg_ratio_converges_witness_weighted_valuation_3 h).neg.congr' ?_)
  filter_upwards [asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S, asymptotic_bounds_and_scaling.j_at_least_one R] with i h₁ h₂
  rw [degree_of]
  field_simp
theorem bounded_degree_condition_witness_weighted_valuation.D_bound_le_neg (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.D (S.definable_x T) ≤ -S.digit_weighted_with_piecewise_gamma T :=
  (S.height_bound_by_D (bounded_degree_condition_witness_weighted_valuation.first_component_of_image h)).trans_eq (bounded_degree_condition_witness_weighted_valuation.ht_of_transformed_equals_neg h)
private theorem formula_witness_weighted_valuation_3 (T : S.neighborhood_structure) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.scaled_sequence (S.shifted_scaled_element T) i =
    (step_function_structure_entropy_decomposition_determinant.lift_equiv (T i)).translate_step (-(((⌊(S.lam i : ℝ) * finite_strict_complete_distance.theta_log_map (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have hl : (0 : ℝ) < S.lam i := by linarith
  have kernel_nonzero : (S.lam i : ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
  ext a
  rw [step_scaling_formula _ hi]
  simp only [shifted_scaled_element, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply kernel_nonzero, NNReal.coe_natCast,
    sub_neg_eq_add]
  congr 1
  field_simp
theorem bounded_degree_condition_witness_weighted_valuation.of_image_eq_x (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.pair_shift (S.definable_x T) = (step_function_structure_entropy_decomposition_determinant.lift_equiv (S.zmod_char_group_homomorphism T)).is_rat_of := by
  obtain ⟨γ, e⟩ : ∃ γ, S.pair_shift (S.definable_x T) = (step_function_structure_entropy_decomposition_determinant.lift_equiv (S.zmod_char_group_homomorphism T)).translate_step γ := ⟨_, by
    rw [← (structure_lt_m.scaled_sequence_in_U_and_value_equals_linear_map (bounded_degree_condition_witness_weighted_valuation.first_component_of_image h)).2,
      S.choose_sub_module_element.ultralimit_respects_ae_equality ((asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S).mono fun i hi => formula_witness_weighted_valuation_3 T hi),
      (S.choose_sub_module_element.ultrafilter_limit_apply (S.choose_sub_module_element.ultrafilter_limit_of_constant_family T).1 (tendsto_to_supremum R.U (C := 1) ?_)).2,
      (S.choose_sub_module_element.ultrafilter_limit_of_constant_family T).2]
    filter_upwards [asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hi
    rw [abs_neg, abs_div, abs_of_nonneg (floor_in_Icc T i).1, Nat.abs_cast, div_le_one (by linarith)]
    exact (floor_in_Icc T i).2⟩
  rw [← step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant opaque_product_equals_one _ γ, ← e, step_function_structure_entropy_decomposition_determinant.is_rat_of, map_zero_witness_weighted_valuation, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
theorem bounded_degree_condition_witness_weighted_valuation.commutes_with_witness_weighted_valuation (h : S.bounded_degree_condition_witness_weighted_valuation T) (x : S.X) :
    normed_lattice_class.fin_sum_inclusion (S.definable_x T) x = normed_smul_metric_space.fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (S.zmod_char_group_homomorphism T)) (S.pair_shift x) := by
  rw [← (map_is (S := S)).fin_sum_inclusion, bounded_degree_condition_witness_weighted_valuation.of_image_eq_x h, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, map_zero_witness_weighted_valuation, mul_zero,
    add_zero]
theorem bounded_degree_condition_witness_weighted_valuation.dist_squared_bound_witness_weighted_valuation (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') :
    dist (S.definable_x T) (S.definable_x T') ^ 2 ≤ D1_lt_d (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') := by
  rw [← (map_is (S := S)).preserves_distance_isometry_preservation, bounded_degree_condition_witness_weighted_valuation.of_image_eq_x h, bounded_degree_condition_witness_weighted_valuation.of_image_eq_x h', ← step_function_structure_entropy_decomposition_determinant.dist_sq_eq_inner]
  exact pow_le_pow_left₀ dist_nonneg (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (opaque_product_equals_one (S := S)) _ _) 2
private theorem preserves_binary_op {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.is_rat_of ⊞₂ v.is_rat_of = (u ⊞₂ v).is_rat_of := by
  have e : ∀ (a b : step_function_structure_entropy_decomposition_determinant L) (c : ℝ), a ⊞₂ b.translate_step c = (a ⊞₂ b).translate_step c := fun a b c => by
    rw [normed_smul_metric_space.op_commutativity, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity]
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, e, step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  congr 1
  ring
theorem bounded_degree_condition_witness_weighted_valuation.join_meet_decomposition (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') :
    (S.definable_x T ⊞ S.definable_x T' : S.X) = S.definable_x (T ⊔ T') ⊞ S.definable_x (T ⊓ T') := by
  refine section_construction_injective ?_
  rw [(map_is (S := S)).box, (map_is (S := S)).box, bounded_degree_condition_witness_weighted_valuation.of_image_eq_x h, bounded_degree_condition_witness_weighted_valuation.of_image_eq_x h',
    bounded_degree_condition_witness_weighted_valuation.of_image_eq_x (h.height_sup_le_bounded_arithmetic_instances_3 h'), bounded_degree_condition_witness_weighted_valuation.of_image_eq_x (h.good_map_inter h'), preserves_binary_op, preserves_binary_op, S.ultraproduct_map_preserves_sup, S.ultraproduct_map_preserves_inf,
    step_function_structure_entropy_decomposition_determinant.binary_sup_inf_step_identity]
end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
