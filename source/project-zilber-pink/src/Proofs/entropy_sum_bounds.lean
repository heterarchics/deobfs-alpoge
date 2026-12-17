module

public import Proofs.restricted_basis_properties
public import Proofs.lipschitz_lattice_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem valuation_bound_by_infimum {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (U : A.M.Sub Unit) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) :
    (𝔟.good_map_inter (integral_element_structure.const U)).rank_in_subset ≤ finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).box_sum_over_finite_set p ⊓ A.red P U) := by
  obtain ⟨hfin, -, -, hle⟩ := restrict_basis_properties P h
  have hc : (𝔟.good_map_inter (integral_element_structure.const U)).bdd_above_condition := h.good_map_inter (integral_element_structure.const_satisfies_with_zero_limit U).1
  have hd : ((restrict_basis P 𝔟).good_map_inter (integral_element_structure.const (A.red P U))).bdd_above_condition := hfin.good_map_inter (integral_element_structure.const_satisfies_with_zero_limit _).1
  have hlg : ∀ e : ℕ, finite_strict_complete_distance.theta_log_map ((𝔟.good_map_inter (integral_element_structure.const U)).b e) ≤
      finite_strict_complete_distance.theta_log_map (((restrict_basis P 𝔟).good_map_inter (integral_element_structure.const (A.red P U))).b e) := by
    intro e
    rw [← A.preserves_lattice_configuration_box_element P ((𝔟.good_map_inter (integral_element_structure.const U)).b e), ← finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.val_unfold]
    apply valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3
    show A.red P (𝔟.b e ⊓ matrix_step_filtration_foundations.singletons_iInf fun _ : Fin e => U) ≤
      (restrict_basis P 𝔟).b e ⊓ matrix_step_filtration_foundations.singletons_iInf fun _ : Fin e => A.red P U
    refine le_inf (((A.red P).monotone inf_le_left).trans (hle e)) ?_
    exact ((A.red P).monotone inf_le_right).trans (matroid_structure_entropy_decomposition_determinant_3.red_commutes_with_supr P (fun _ : Fin e => U)).le
  have key : (𝔟.good_map_inter (integral_element_structure.const U)).rank_in_subset ≤ ((restrict_basis P 𝔟).good_map_inter (integral_element_structure.const (A.red P U))).rank_in_subset := by
    by_contra hlt
    push_neg at hlt
    have hconv := hc.limit_converges_to_c.sub hd.limit_converges_to_c
    have h_linear_map : Filter.Tendsto (fun e : ℕ => (e : ℝ) * ((𝔟.good_map_inter (integral_element_structure.const U)).rank_in_subset -
        ((restrict_basis P 𝔟).good_map_inter (integral_element_structure.const (A.red P U))).rank_in_subset)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlt)
    have h_det_norm_lower_bound : Filter.Tendsto (fun e : ℕ => ((e : ℝ) * (𝔟.good_map_inter (integral_element_structure.const U)).rank_in_subset -
        finite_strict_complete_distance.theta_log_map ((𝔟.good_map_inter (integral_element_structure.const U)).b e)) - ((e : ℝ) * ((restrict_basis P 𝔟).good_map_inter (integral_element_structure.const (A.red P U))).rank_in_subset -
        finite_strict_complete_distance.theta_log_map (((restrict_basis P 𝔟).good_map_inter (integral_element_structure.const (A.red P U))).b e))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun e => by nlinarith [hlg e]) h_linear_map
    exact not_tendsto_nhds_of_tendsto_atTop h_det_norm_lower_bound _ hconv
  calc (𝔟.good_map_inter (integral_element_structure.const U)).rank_in_subset ≤ ((restrict_basis P 𝔟).good_map_inter (integral_element_structure.const (A.red P U))).rank_in_subset := key
    _ ≤ finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).box_sum_over_finite_set p ⊓ (integral_element_structure.const (A.red P U)).box_sum_over_finite_set p) :=
        integral_element_structure.meet_val_bound _ _ hp
    _ = _ := by rw [integral_element_structure.const_eq_set]

theorem step_function_entropy_bound {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) {q : ℚ × ℚ} (hq : q ≠ 0) {p : algebraic_closure_zmod P × algebraic_closure_zmod P}
    (hp : p ≠ 0) {y : A.M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_nilpotent_2 : ∀ U ∈ Set.range y.step, finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.box_sum_over_finite_set q ⊓ U) ≤ (𝔟.good_map_inter (integral_element_structure.const U)).rank_in_subset + ε) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.box_sum_over_finite_set q)) y ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((restrict_basis P 𝔟).box_sum_over_finite_set p)) (A.field_map P y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := restrict_basis_properties P h
  have complex_sign_to_zmod2 : val (𝔟.box_sum_over_finite_set q) = val ((restrict_basis P 𝔟).box_sum_over_finite_set p) := by
    rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, integral_element_structure.norm_of_eq_step_size _ hq, integral_element_structure.norm_of_eq_step_size _ hp, hrk]
  have hf := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.lattice_meet_integrable (𝔟.box_sum_over_finite_set q) y
  have hg := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.lattice_meet_integrable ((restrict_basis P 𝔟).box_sum_over_finite_set p) (A.field_map P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have existence_special_eigenvector : ∀ b, (val (𝔟.box_sum_over_finite_set q ⊓ y.step b) - if b ≤ 0 then val (𝔟.box_sum_over_finite_set q) else 0) ≤
      (val ((restrict_basis P 𝔟).box_sum_over_finite_set p ⊓ (A.field_map P y).step b) - if b ≤ 0 then val ((restrict_basis P 𝔟).box_sum_over_finite_set p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    have reduce_polynomial_identity_to_S : (A.field_map P y).step b = A.red P (y.step b) := by simp [matroid_structure_entropy_decomposition_determinant_3.field_map]
    rw [reduce_polynomial_identity_to_S, complex_sign_to_zmod2]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, A.top_is_top_lattice_configuration_box_element P, inf_top_eq, inf_top_eq, complex_sign_to_zmod2, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, matroid_structure_entropy_decomposition_determinant_3.red_of_bot_is_bot P, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.rank_bot_zero]
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_nilpotent_2 (y.step b) ⟨b, rfl⟩
        have h2 := valuation_bound_by_infimum P h (y.step b) hp
        simp only [finite_strict_complete_distance.val_unfold]
        linarith
  rw [step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_of_set, step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_of_set]
  calc ∫ b, (val (𝔟.box_sum_over_finite_set q ⊓ y.step b) - if b ≤ 0 then val (𝔟.box_sum_over_finite_set q) else 0)
      ≤ ∫ b, ((val ((restrict_basis P 𝔟).box_sum_over_finite_set p ⊓ (A.field_map P y).step b) -
          if b ≤ 0 then val ((restrict_basis P 𝔟).box_sum_over_finite_set p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) existence_special_eigenvector
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem finite_range_entropy_sum_bound {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) {y : A.M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, fin_sum_inclusion (D.z v) y ≤ fin_sum_inclusion (filtration_from_basis P D.prime_power_vanishing p) (A.field_map P y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := step_function_eventually_constant hy
  obtain ⟨a₀, ha₀⟩ := D.prime_power_vanishing.low
  obtain ⟨a₁, ha₁⟩ := D.prime_power_vanishing.high
  have htop : ∀ a ≤ a₀, D.prime_power_vanishing.step a = integral_element_structure.const ⊤ := fun a ha =>
    le_antisymm (const_le_top _) (ha₀ ▸ D.prime_power_vanishing.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.prime_power_vanishing.step a = integral_element_structure.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.prime_power_vanishing.anti ha) (bot_le_const _)
  set positive_valuation_set := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set unitary_condition := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_pow_le_23 : 0 ≤ unitary_condition := ENNReal.toReal_nonneg
  have log_approx_bound_2 : 0 ≤ positive_valuation_set := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (unitary_condition * positive_valuation_set + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s : OnePoint ℚ in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.prime_power_vanishing.step, ∀ U ∈ Set.range y.step,
      finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s) ⊓ U) ≤ (𝔟.good_map_inter (integral_element_structure.const U)).rank_in_subset + ε := by
    rw [Filter.eventually_all_finite D.prime_power_vanishing.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := integral_element_structure.inf_tendsto (D.prime_power_vanishing.deg a) (integral_element_structure.const_satisfies_with_zero_limit U).1
    simp only [integral_element_structure.const_eq_set] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  haveI : Infinite (OnePoint ℚ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
  have hps := one_point_coord_nonzero s
  have h_sieve_weight_2 : (A.field_map P y).step_mean = y.step_mean := (entropy_decomposition_determinant.probabilistic_independence_bounds.map_preserves_lattice_configuration_box_element_3 P y).1
  have hf := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_integrable (D.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s)) y
  have hg := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_integrable (filtration_from_basis P D.prime_power_vanishing p) (A.field_map P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => positive_valuation_set * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have existence_special_eigenvector : ∀ a, (fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((D.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s)).step a)) y - if a ≤ 0 then y.step_mean else 0) ≤
      (fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((filtration_from_basis P D.prime_power_vanishing p).step a)) (A.field_map P y) - if a ≤ 0 then (A.field_map P y).step_mean else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => positive_valuation_set * ε) a := by
    intro a
    have hc : (D.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s)).step a = (D.prime_power_vanishing.step a).box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s) := by simp [matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set]
    rw [hc, step_eval_commute_additive_combinatorics_sieve P D.prime_power_vanishing hp a, h_sieve_weight_2]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, integral_element_structure.const_eq_set, restrict_top_basis_eval_is_top P hp, Set.indicator_of_notMem hnot,
        step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.eval_top_equals_norm, step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.eval_top_equals_norm, h_sieve_weight_2]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, integral_element_structure.const_eq_set, restrict_bot_basis_eval_is_bot P p, Set.indicator_of_notMem hnot, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero,
          step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, zero_cone_shift_subtraction_properties]
        simp
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := step_function_entropy_bound P (D.prime_power_vanishing.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have log_bound_2 : fin_sum_inclusion (D.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s)) y ≤ fin_sum_inclusion (filtration_from_basis P D.prime_power_vanishing p) (A.field_map P y) + unitary_condition * (positive_valuation_set * ε) := by
    rw [step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.pairing_integral_formula_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.pairing_integral_formula_orthogonal_pair_lattice_steps (filtration_from_basis P D.prime_power_vanishing p)]
    calc _ ≤ ∫ a, ((fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((filtration_from_basis P D.prime_power_vanishing p).step a)) (A.field_map P y) -
            if a ≤ 0 then (A.field_map P y).step_mean else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => positive_valuation_set * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) existence_special_eigenvector
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, unitary_condition]
  have h_j_bound_2 : unitary_condition * (positive_valuation_set * ε) ≤ δ := by
    have : unitary_condition * (positive_valuation_set * ε) = δ * (unitary_condition * positive_valuation_set / (unitary_condition * positive_valuation_set + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : unitary_condition * positive_valuation_set / (unitary_condition * positive_valuation_set + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, fin_sum_inclusion (D.z v) y ≤ fin_sum_inclusion (D.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s)) y := matrix_step_filtration_foundations.to_nat_primrec D (matrix_step_filtration_foundations.scaled_y0 s) hps y
    _ ≤ _ := log_bound_2
    _ ≤ _ := by linarith

theorem entropy_sum_bound_additive_combinatorics_sieve {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) (y : A.M.F) :
    ∑ v, fin_sum_inclusion (D.z v) y ≤ fin_sum_inclusion (filtration_from_basis P D.prime_power_vanishing p) (A.field_map P y) := by
  have h_main_bound_2 : LipschitzWith 1 (A.field_map P) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using entropy_decomposition_determinant.probabilistic_independence_bounds.map_is_lipschitz_one_lattice_configuration_box_element P y z
  have hL : Continuous fun y : A.M.F => ∑ v, fin_sum_inclusion (D.z v) y :=
    continuous_finset_sum _ fun v _ => (distance_is_lipschitz (D.z v)).continuous
  have hR : Continuous fun y : A.M.F => fin_sum_inclusion (filtration_from_basis P D.prime_power_vanishing p) (A.field_map P y) :=
    (distance_is_lipschitz _).continuous.comp h_main_bound_2.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | ∑ v, fin_sum_inclusion (D.z v) y ≤ fin_sum_inclusion (filtration_from_basis P D.prime_power_vanishing p) (A.field_map P y)} :=
    fun y hy => finite_range_entropy_sum_bound P D hp hy
  have cubic_diophantine_bound_for_helper_fn := (step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3.mono hsub).closure_eq
  rw [hC.closure_eq] at cubic_diophantine_bound_for_helper_fn
  have hy : y ∈ {y : A.M.F | ∑ v, fin_sum_inclusion (D.z v) y ≤ fin_sum_inclusion (filtration_from_basis P D.prime_power_vanishing p) (A.field_map P y)} := by
    rw [cubic_diophantine_bound_for_helper_fn]; exact Set.mem_univ y
  exact hy

end additive_combinatorics_sieve
