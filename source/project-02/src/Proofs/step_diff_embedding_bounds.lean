module

public import Proofs.lattice_hom_ultraproduct
public import Proofs.step_indicator_integral_2
import Proofs.step_function_infimum
import Proofs.evaluation_lipschitz_scaling
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L] {T K : L} {x : step_function_structure_entropy_decomposition_determinant L} {c : ℝ}

theorem step_diff_upper_bound (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    inner_product_form (is_unit_of_is_unit_submodule T) x - inner_product_form (is_unit_of_is_unit_submodule K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : residue_map_abbrev K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_eq_top_le ha]; exact le_top
    · rw [const_step_eq_bot_gt ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := average_monotone le
  rwa [val_apply_subtraction, mass_const] at mean

theorem step_diff_lower_bound (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ inner_product_form (is_unit_of_is_unit_submodule T) x - inner_product_form (is_unit_of_is_unit_submodule K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ residue_map_abbrev K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_eq_top_le ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [const_step_eq_bot_gt ha]; exact bot_le
  have mean := average_monotone le
  rwa [val_apply_subtraction, mass_const] at mean

private theorem step_inf_monotone_sup_inf (T K : L) {a b : ℝ} (h : b ≤ a) :
    (is_unit_of_is_unit_submodule T).step a ⊓ (is_unit_of_is_unit_submodule K).step b ≤ (is_unit_of_is_unit_submodule (T ⊔ K)).step a ⊓ (is_unit_of_is_unit_submodule (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((is_unit_of_is_unit_submodule T).anti h)).trans ?_)
  · simp only [indicator_step_eq_ite]
    split_ifs <;> simp
  · simp only [indicator_step_eq_ite]
    split_ifs <;> simp

theorem binary_sup_meet_distributivity (T K : L) : is_unit_of_is_unit_submodule T ⊞₂ is_unit_of_is_unit_submodule K = is_unit_of_is_unit_submodule (T ⊔ K) ⊞₂ is_unit_of_is_unit_submodule (T ⊓ K) := by
  refine le_antisymm_via_norm (fun c => ?_) ?_
  · rw [add_step, add_step]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (step_inf_monotone_sup_inf T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact step_inf_monotone_sup_inf K T h
  · simp only [sup_additivity_of_v, mass_of_L_eq_val, valued_lattice.val_add_lattice, le_refl]

theorem step_inf_le_step_sum_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  step_infimum_bounded_by_sum_step x y a b

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.degree_bound_structure}

theorem lam_zero_one : entropy_decomposition_determinant.top_val S.target_type_from_choose_construction = 1 :=
  tendsto_nhds_unique S.lattice_hom_data.rank_tendsto_limit (by simpa only [asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation] using tendsto_const_nhds)

private theorem scaled_dist_formula (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.scaled_sequence y i) (S.scaled_sequence y' i) = dist (y i) (y' i) / S.lam i := by
  rw [scaled_sequence, scaled_sequence, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem scaled_inner_product_formula (y y' : ℕ → S.A.M.F) (i : ℕ) :
    normed_smul_metric_space.inner_product_form (S.scaled_sequence y i) (S.scaled_sequence y' i) = normed_smul_metric_space.inner_product_form (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [scaled_sequence, scaled_sequence, bregman_smul_left, bregman_smul_right, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem scaled_norm_formula (y : ℕ → S.A.M.F) (i : ℕ) : (S.scaled_sequence y i).step_mean = (y i).step_mean / S.lam i := by
  rw [scaled_sequence, step_function_structure_entropy_decomposition_determinant.mass_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem scaled_step_rescaling (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.scaled_sequence y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [scaled_sequence, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem bounded_scaling_implies_cauuchy {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable R.U (S.scaled_sequence y) := by
  refine .bounded_monotone_is_lipschitz (a + 1) ?_
  filter_upwards [h, S.lam_ge_one_parameter_bounds_inequalities] with i hi h₁
  refine ((hi.exists_bounded.smul _).mono ?_).scale_by_idempotent
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem homogeneous_eval_membership_relation.membership_implies_cauchy (h : S.homogeneous_eval_membership_relation y x.1) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable R.U (S.scaled_sequence y) := by
  refine .approximable_implies_cauchy fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, approximation_step_frobenius_approximation_convergence⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.scaled_sequence y', bounded_scaling_implies_cauuchy approximation_step_frobenius_approximation_convergence, ?_⟩
  simp only [scaled_dist_formula]
  exact (h.distance_tendsto rep).eventually_le_const close

theorem homogeneous_eval_membership_relation.membership_implies_cauchy_and_limit (h : S.homogeneous_eval_membership_relation y x.1) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable R.U (S.scaled_sequence y) ∧ S.lattice_hom_data.limit_of_bounded_antitone (S.scaled_sequence y) = S.pair_shift x := by
  refine ⟨h.membership_implies_cauchy, dist_eq_zero.1 ?_⟩
  have lim := S.lattice_hom_data.distance_tendsto h.membership_implies_cauchy (homogeneous_eval_membership_relation.membership_implies_cauchy (S.rep_satisfies_homogeneous_polynomial_eval x))
  simp only [scaled_dist_formula] at lim
  exact (tendsto_nhds_unique lim (h.distance_tendsto (S.rep_satisfies_homogeneous_polynomial_eval x))).trans (dist_self _)

theorem limit_map_well_defined : isometry_2 S.pair_shift := by
  refine ⟨fun x z => ?_⟩
  have lim := S.lattice_hom_data.inner_product_tendsto (homogeneous_eval_membership_relation.membership_implies_cauchy (S.rep_satisfies_homogeneous_polynomial_eval x)) (homogeneous_eval_membership_relation.membership_implies_cauchy (S.rep_satisfies_homogeneous_polynomial_eval z))
  simp only [scaled_inner_product_formula] at lim
  exact tendsto_nhds_unique lim (homogeneous_eval_membership_relation.inner_product_tendsto (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval z))

theorem limit_map_norm_zero (x : S.X) : (S.pair_shift x).step_mean = 0 := by
  have lim := S.lattice_hom_data.norm_tendsto (homogeneous_eval_membership_relation.membership_implies_cauchy (S.rep_satisfies_homogeneous_polynomial_eval x))
  simp only [scaled_norm_formula] at lim
  exact tendsto_nhds_unique lim (S.rep_satisfies_homogeneous_polynomial_eval x).1.mean.tendsto_div_nhds_zero

theorem sigma_map_injective : Function.Injective S.pair_shift := fun x z h =>
  dist_eq_zero.1 (by rw [← limit_map_well_defined.dist_preserved, h, dist_self])

private theorem limit_submodule_monotone (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.mk_word T ≤ S.mk_word T' :=
  S.lattice_hom_data.cls_le_iff_tendsto_rel_zero.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (rel_eq_zero_of_le_modular_lattice_metric hi).symm))

theorem homogeneous_eval_membership_relation.step_le_of_ratio_limit_le (h : S.homogeneous_eval_membership_relation y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.mk_word (fun i => (y i).step (b i)) ≤ (S.pair_shift x).step β := by
  rw [← h.membership_implies_cauchy_and_limit.2, S.lattice_hom_data.ultrafilter_limit_step_eq_iInf h.membership_implies_cauchy]
  refine le_iInf₂ fun c hc => limit_submodule_monotone ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.lam_ge_one_parameter_bounds_inequalities] with i hi h₁
  rw [scaled_step_rescaling y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem homogeneous_eval_membership_relation.step_ge_of_ratio_limit_lt (h : S.homogeneous_eval_membership_relation y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.pair_shift x).step β ≤ S.mk_word fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.membership_implies_cauchy_and_limit.2, S.lattice_hom_data.ultrafilter_limit_step_eq_iInf h.membership_implies_cauchy]
  refine (iInf₂_le c hc').trans (limit_submodule_monotone ?_)
  filter_upwards [hb.eventually_le_const hc, S.lam_ge_one_parameter_bounds_inequalities] with i hi h₁
  rw [scaled_step_rescaling y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem lam_mul_j_eventually_ge_const (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.lam_tendsto_at_top_sieve_tower_construction.atTop_mul_atTop₀ ultrafilter_growth_data.ultrafilter_J_tendsto_atTop).eventually_ge_atTop c

private theorem bounded_degree_condition_witness_weighted_valuation.deg_join_meet_bounded_witness_weighted_valuation_2 (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', lam_mul_j_eventually_ge_const (S := S) 4] with i hi hi' four
  have main := S.d.set_valuation_le_sup (h.word i) (h'.word i)
  have negative_inner_sum : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_join_defect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem bounded_degree_condition_witness_weighted_valuation.sup_2 (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : S.bounded_degree_condition_witness_weighted_valuation (T ⊔ T') :=
  ⟨fun i => adelic_structure.vanishing_sup (h.word i) (h'.word i), (h.deg_join_meet_bounded_witness_weighted_valuation_2 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (adelic_structure.vanishing_inter (h.word i) (h'.word i))))⟩

theorem bounded_degree_condition_witness_weighted_valuation.combine_2 (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : S.bounded_degree_condition_witness_weighted_valuation (T ⊓ T') :=
  ⟨fun i => adelic_structure.vanishing_inter (h.word i) (h'.word i), (h.deg_join_meet_bounded_witness_weighted_valuation_2 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (adelic_structure.vanishing_sup (h.word i) (h'.word i))))⟩

private theorem bounded_degree_condition_witness_weighted_valuation.deg_bounded_by_lam_j (h : S.bounded_degree_condition_witness_weighted_valuation T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem bounded_degree_condition_witness_weighted_valuation.deg_ratio_converges_witness_weighted_valuation_2 (h : S.bounded_degree_condition_witness_weighted_valuation T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.sup_value T)) := by
  obtain ⟨C, hC⟩ := h.deg_bounded_by_lam_j
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U (C := C) ?_
  filter_upwards [hC, lam_mul_j_eventually_ge_const (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem unit_sub_eval_eq_one (U : S.A.M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by simp), step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, low, high]

private theorem floor_scaled_value_in_interval (T : S.degree_bound_structure) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * finite_strict_complete_distance.neg_log (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ finite_strict_complete_distance.neg_log (T i) := valued_complete_lattice.padic_val_nonneg_from_norm_bound (T i)
  have h₁ : finite_strict_complete_distance.neg_log (T i) ≤ 1 := (valued_complete_lattice.val_le_top (T i)).trans_eq (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem satisfies_condition_witness_weighted_valuation (T : S.degree_bound_structure) (i : ℕ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (S.shifted_scaled_element T i) (S.lam i) := by
  have approximation_step_frobenius_approximation_convergence := (unit_sub_eval_eq_one (T i)).smul (S.lam i)
  have shift := floor_scaled_value_in_interval T i
  refine ⟨?_, ?_, approximation_step_frobenius_approximation_convergence.exists_bounded.high _ ?_⟩
  · simpa only [shifted_scaled_element, Int.cast_neg] using (approximation_step_frobenius_approximation_convergence.is_unit_translation (-⌊(S.lam i : ℝ) * finite_strict_complete_distance.neg_log (T i)⌋)).1
  · rw [shifted_scaled_element, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.admissible_smul_unfold, step_function_structure_entropy_decomposition_determinant.scale_step_eq_div]
    split_ifs
    · exact step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by linarith [shift.2])
    · exact step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem is_fract (T : S.degree_bound_structure) (i : ℕ) : (S.shifted_scaled_element T i).step_mean = Int.fract (S.lam i * finite_strict_complete_distance.neg_log (T i)) := by
  rw [shifted_scaled_element, step_function_structure_entropy_decomposition_determinant.mass_add_const, step_function_structure_entropy_decomposition_determinant.mass_smul, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation, Int.fract, finite_strict_complete_distance.val_unfold,
    NNReal.coe_natCast]
  ring

private theorem d_equals_neg_scaled_deg (T : S.degree_bound_structure) (i : ℕ) : S.d.D (S.shifted_scaled_element T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [shifted_scaled_element, S.d.D_smul_scaling, S.d.D_of_lifted_sub, NNReal.coe_natCast, mul_neg]

private theorem bounded_degree_condition_witness_weighted_valuation.satisfies_witness_weighted_valuation_2 (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.ext_is_good (S.shifted_scaled_element T) := by
  refine ⟨fun i => ((adelic_structure.finite_step_range_condition.is_unit_of_is_unit_submodule (h.word i)).smul _).is_unit_translation _, ⟨S.lam, satisfies_condition_witness_weighted_valuation T, asymptotic_bounds_and_scaling.lam_is_O_j_pow_one_tenth S⟩,
    asymptotic_bounds_and_scaling.f_is_small_o_lam S (asymptotic_bounds_and_scaling.bounded_seq_div_lambda_tendsto_zero S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [is_fract, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.deg_bounded_by_lam_j
    refine .of_bound C ?_
    filter_upwards [hC, asymptotic_bounds_and_scaling.eventually_pos_lambda_times_J S] with i hi pos
    rw [d_equals_neg_scaled_deg, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem bounded_degree_condition_witness_weighted_valuation.embedding_preserves_first_projection (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.homogeneous_eval_membership_relation (S.shifted_scaled_element T) (S.norm_of_finset T).1 := by
  obtain ⟨w, hw⟩ := h.satisfies_witness_weighted_valuation_2.adjoin_root_element_decomposition ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (satisfies_condition_witness_weighted_valuation T i).exists_bounded.bounded_z_le_R (Nat.cast_nonneg _) (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A).le⟩
  have bdd : w ∈ S.specialized_witness_weighted_valuation_3 1 := ⟨_, hw, .of_forall fun i => by simpa using satisfies_condition_witness_weighted_valuation T i⟩
  have ex : ∃ x : S.X, S.homogeneous_eval_membership_relation (S.shifted_scaled_element T) x.1 := ⟨⟨w, specialized_witness_weighted_valuation_3.chain_from_atTop_convergence bdd⟩, hw⟩
  rw [norm_of_finset, dite_eq_left ex]
  exact ex.choose_spec

theorem bounded_degree_condition_witness_weighted_valuation.height_negation_under_embedding (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.ht (S.shifted_scaled_element T) = -S.sup_value T := by
  refine ultrafilter_val_eq_of_equiv (h.deg_ratio_converges_witness_weighted_valuation_2.neg.congr' ?_)
  filter_upwards [S.lam_ge_one_parameter_bounds_inequalities] with i h₁
  rw [d_equals_neg_scaled_deg, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem bounded_degree_condition_witness_weighted_valuation.degree_bound_under_embedding (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.D (S.norm_of_finset T) ≤ -S.sup_value T := (S.depth_bounded_by_height h.embedding_preserves_first_projection).trans_eq h.height_negation_under_embedding

private theorem coordinate_formula_via_floor (T : S.degree_bound_structure) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.scaled_sequence (S.shifted_scaled_element T) i =
    (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (T i)).is_unit_translation (-(((⌊(S.lam i : ℝ) * finite_strict_complete_distance.neg_log (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [scaled_step_rescaling _ hi, shifted_scaled_element, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendsto_shift_pole (T : S.degree_bound_structure) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * finite_strict_complete_distance.neg_log (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.mk_word T))) := by
  have small := asymptotic_bounds_and_scaling.bounded_seq_div_lambda_tendsto_zero S (f := fun i => Int.fract (S.lam i * finite_strict_complete_distance.neg_log (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.lattice_hom_data.tendsto_val T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.lam_ge_one_parameter_bounds_inequalities] with i h₁
  rw [Int.fract, finite_strict_complete_distance.val_unfold]
  field_simp
  ring

theorem bounded_degree_condition_witness_weighted_valuation.embedding_second_projection_identity (h : S.bounded_degree_condition_witness_weighted_valuation T) : S.pair_shift (S.norm_of_finset T) = (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S.mk_word T)).shift_by_neg_mean := by
  rw [← h.embedding_preserves_first_projection.membership_implies_cauchy_and_limit.2, S.lattice_hom_data.ultrafilter_limit_congr_ultraproduct_limit_completeness_2 (S.lam_ge_one_parameter_bounds_inequalities.mono fun _ => coordinate_formula_via_floor T),
    (S.lattice_hom_data.ultrafilter_limit_apply_conv (S.lattice_hom_data.ultraprod_const_map_cls T).1 (tendsto_shift_pole T).neg).2, (S.lattice_hom_data.ultraprod_const_map_cls T).2, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean,
    step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val]

theorem bounded_degree_condition_witness_weighted_valuation.embedding_compatibility_with_maps (h : S.bounded_degree_condition_witness_weighted_valuation T) (x : S.X) : normed_lattice_class.inner_product_form (S.norm_of_finset T) x = normed_smul_metric_space.inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S.mk_word T)) (S.pair_shift x) := by
  rw [← limit_map_well_defined.inner_product_form, h.embedding_second_projection_identity, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, limit_map_norm_zero, mul_zero, add_zero]

theorem bounded_degree_condition_witness_weighted_valuation.distance_squared_bound_witness_weighted_valuation (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : dist (S.norm_of_finset T) (S.norm_of_finset T') ^ 2 ≤ join_meet_val_diff (S.mk_word T) (S.mk_word T') := by
  rw [← limit_map_well_defined.dist_preserved, h.embedding_second_projection_identity, h'.embedding_second_projection_identity, ← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form]
  exact pow_le_pow_left₀ dist_nonneg (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance lam_zero_one _ _) 2

private theorem sup_additivity_of_projection {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem bounded_degree_condition_witness_weighted_valuation.embedding_preserves_join_meet (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') :
    (S.norm_of_finset T ⊞ S.norm_of_finset T' : S.X) = S.norm_of_finset (T ⊔ T') ⊞ S.norm_of_finset (T ⊓ T') := by
  refine sigma_map_injective ?_
  rw [limit_map_well_defined.box, limit_map_well_defined.box, h.embedding_second_projection_identity, h'.embedding_second_projection_identity, (h.sup_2 h').embedding_second_projection_identity, (h.combine_2 h').embedding_second_projection_identity, sup_additivity_of_projection, sup_additivity_of_projection,
    S.lattice_hom_map_sup, S.lattice_hom_map_inf, step_function_structure_entropy_decomposition_determinant.binary_sup_meet_distributivity]

end ramification_data_hahn_series_order_ramification
end entropy_decomposition_determinant.measure_minkowski_constructions
