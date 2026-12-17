module
public import Proofs.orthogonal_pair_z_function
public import Proofs.step_submodule_rank_defects
public import Proofs.step_projection_volume
public import Proofs.step_indicator_integrals
public import Proofs.lattice_step_functions
public import Proofs.joint_measure_shifts
public import Proofs.reduction_map_monotonicity
public import Proofs.integral_element_lattice
public import Proofs.submodule_relation_props

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem distance_function_lipschitz {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) :
    LipschitzWith (Real.toNNReal (norm_from_origin x)) fun y : step_function_structure_entropy_decomposition_determinant L => inner_product_form x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (norm_nonneg_normed_cone_structure_3 x)]
  exact cross_inner_product_approx x y y'

theorem one_point_map_nonzero_field_valuation_galois_2 {K : Type} [Field K] (s : OnePoint K) : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem step_finite_range_eventual_constant {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem step_commutes_with_projection_field_valuation_galois {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} (c : step_function_structure_matrix_step_filtration_foundations N) (p : K × K) (a : ℝ) :
    (c.support_pair p).step a = (c.step a).support_pair p := by
  show (c.step_is p).to_module_map.step a = _
  rw [step_function_props.step_eval_eq]

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem valuation_bound_by_infimum {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (U : M.Sub Unit) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) :
    (𝔟.inf_2 (integral_element_structure.const U)).rank_in_subset ≤ finite_strict_complete_distance.is_pow_of_succ (M := R) ((Z.restrict_basis 𝔟).support_pair p ⊓ Z.red U) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  have hc : (𝔟.inf_2 (integral_element_structure.const U)).bdd_above_condition := h.inf_2 (integral_element_structure.const_satisfies_with_zero_limit U).1
  obtain ⟨-, hrk, -, -⟩ := Z.restrict_basis_properties hc
  have h1 : Z.restrict_basis (𝔟.inf_2 (integral_element_structure.const U)) ≤ Z.restrict_basis 𝔟 := Z.restrict_basis_monotone (integral_element_structure.meet_le_left_filtration_winding_number_lattice_3 _ _)
  have h2 : Z.restrict_basis (𝔟.inf_2 (integral_element_structure.const U)) ≤ integral_element_structure.const (Z.red U) := by
    rw [← Z.reduction_of_const_submodule]; exact Z.restrict_basis_monotone (integral_element_structure.meet_le_right_filtration_winding_number_lattice_3 _ _)
  rw [← hrk, ← integral_element_structure.norm_of_eq_step_size _ hp]
  apply finite_strict_complete_distance.rank_monotone_in_naturals
  exact le_inf (integral_element_structure.monotone_in_height_filtration_winding_number_lattice h1 p) ((integral_element_structure.monotone_in_height_filtration_winding_number_lattice h2 p).trans (integral_element_structure.const_eq_set _ p).le)

theorem step_function_entropy_bound {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {q : 𝔽 × 𝔽} (hq : q ≠ 0) {p : algebraic_closure_zmod P × algebraic_closure_zmod P}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_nilpotent_3 : ∀ U ∈ Set.range y.step, finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.support_pair q ⊓ U) ≤ (𝔟.inf_2 (integral_element_structure.const U)).rank_in_subset + ε) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.support_pair q)) y ≤
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((Z.restrict_basis 𝔟).support_pair p)) (Z.field_map y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.restrict_basis_properties h
  have complex_sign_to_zmod2 : val (𝔟.support_pair q) = val ((Z.restrict_basis 𝔟).support_pair p) := by
    rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, integral_element_structure.norm_of_eq_step_size _ hq, integral_element_structure.norm_of_eq_step_size _ hp, hrk]
  have hf := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.lattice_meet_integrable (𝔟.support_pair q) y
  have hg := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.lattice_meet_integrable ((Z.restrict_basis 𝔟).support_pair p) (Z.field_map y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have existence_special_eigenvector : ∀ b, (val (𝔟.support_pair q ⊓ y.step b) - if b ≤ 0 then val (𝔟.support_pair q) else 0) ≤
      (val ((Z.restrict_basis 𝔟).support_pair p ⊓ (Z.field_map y).step b) - if b ≤ 0 then val ((Z.restrict_basis 𝔟).support_pair p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    rw [Z.red_step_commutes, complex_sign_to_zmod2]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, Z.red_preserves_top_additive_combinatorics_sieve, inf_top_eq, inf_top_eq, complex_sign_to_zmod2, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, Z.red_of_bot_is_bot, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.rank_bot_zero]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_nilpotent_3 (y.step b) ⟨b, rfl⟩
        have h2 := Z.valuation_bound_by_infimum h (y.step b) hp
        simp only [finite_strict_complete_distance.val_unfold]
        linarith
  rw [step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_of_set, step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_of_set]
  calc ∫ b, (val (𝔟.support_pair q ⊓ y.step b) - if b ≤ 0 then val (𝔟.support_pair q) else 0)
      ≤ ∫ b, ((val ((Z.restrict_basis 𝔟).support_pair p ⊓ (Z.field_map y).step b) -
          if b ≤ 0 then val ((Z.restrict_basis 𝔟).support_pair p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) existence_special_eigenvector
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem finite_range_entropy_sum_bound {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, inner_product_form (D.z v) y ≤ inner_product_form (Z.filtration_from_basis D.mk_step_function_data p) (Z.field_map y) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := step_finite_range_eventual_constant hy
  obtain ⟨a₀, ha₀⟩ := D.mk_step_function_data.low
  obtain ⟨a₁, ha₁⟩ := D.mk_step_function_data.high
  have htop : ∀ a ≤ a₀, D.mk_step_function_data.step a = integral_element_structure.const ⊤ := fun a ha =>
    le_antisymm (integral_element_structure.const_le_top _) (ha₀ ▸ D.mk_step_function_data.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.mk_step_function_data.step a = integral_element_structure.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.mk_step_function_data.anti ha) (integral_element_structure.bot_le_const _)
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_3 := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set unitary_condition := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_pow_le_35 : 0 ≤ unitary_condition := ENNReal.toReal_nonneg
  have log_approx_bound_2 : 0 ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (unitary_condition * algebraic_closure_zmod_p_probabilistic_independence_bounds_3 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.mk_step_function_data.step, ∀ U ∈ Set.range y.step,
      finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s) ⊓ U) ≤ (𝔟.inf_2 (integral_element_structure.const U)).rank_in_subset + ε := by
    rw [Filter.eventually_all_finite D.mk_step_function_data.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := integral_element_structure.inf_tendsto (D.mk_step_function_data.deg a) (integral_element_structure.const_satisfies_with_zero_limit U).1
    simp only [integral_element_structure.const_eq_set] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have : Infinite (OnePoint 𝔽) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
  have hps := one_point_map_nonzero_field_valuation_galois_2 s
  have h_sieve_weight_2 : (Z.field_map y).step_mean = y.step_mean := (Z.restriction_preserves_invariants y).1
  have hf := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_integrable (D.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s)) y
  have hg := step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.inner_product_step_integrable (Z.filtration_from_basis D.mk_step_function_data p) (Z.field_map y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_3 * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have existence_special_eigenvector : ∀ a, (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((D.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s)).step a)) y - if a ≤ 0 then y.step_mean else 0) ≤
      (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((Z.filtration_from_basis D.mk_step_function_data p).step a)) (Z.field_map y) - if a ≤ 0 then (Z.field_map y).step_mean else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_3 * ε) a := by
    intro a
    have hr : (Z.filtration_from_basis D.mk_step_function_data p).step a = (Z.restrict_basis (D.mk_step_function_data.step a)).support_pair p := step_commutes_with_projection_field_valuation_galois _ p a
    rw [step_commutes_with_projection_field_valuation_galois, hr, h_sieve_weight_2]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, integral_element_structure.const_eq_set, Z.reduction_of_const_submodule, Z.red_preserves_top_additive_combinatorics_sieve, integral_element_structure.const_eq_set, Set.indicator_of_notMem hnot,
        step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.eval_top_equals_norm, step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.eval_top_equals_norm, h_sieve_weight_2]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, integral_element_structure.const_eq_set, Z.reduction_of_const_submodule, Z.red_of_bot_is_bot, integral_element_structure.const_eq_set, Set.indicator_of_notMem hnot,
          step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, zero_cone_shift_subtraction_properties]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.step_function_entropy_bound (D.mk_step_function_data.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have log_bound_8 : inner_product_form (D.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s)) y ≤ inner_product_form (Z.filtration_from_basis D.mk_step_function_data p) (Z.field_map y) + unitary_condition * (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 * ε) := by
    rw [step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.pairing_integral_formula_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.pairing_integral_formula_orthogonal_pair_lattice_steps (Z.filtration_from_basis D.mk_step_function_data p)]
    calc _ ≤ ∫ a, ((inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((Z.filtration_from_basis D.mk_step_function_data p).step a)) (Z.field_map y) -
            if a ≤ 0 then (Z.field_map y).step_mean else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_3 * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) existence_special_eigenvector
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, unitary_condition]
  have h_j_bound_2 : unitary_condition * (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 * ε) ≤ δ := by
    have : unitary_condition * (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 * ε) = δ * (unitary_condition * algebraic_closure_zmod_p_probabilistic_independence_bounds_3 / (unitary_condition * algebraic_closure_zmod_p_probabilistic_independence_bounds_3 + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : unitary_condition * algebraic_closure_zmod_p_probabilistic_independence_bounds_3 / (unitary_condition * algebraic_closure_zmod_p_probabilistic_independence_bounds_3 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, inner_product_form (D.z v) y ≤ inner_product_form (D.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s)) y := matrix_step_filtration_foundations.u0_lower_bound D (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s) hps y
    _ ≤ _ := log_bound_8
    _ ≤ _ := by linarith

theorem entropy_sum_bound_additive_combinatorics_sieve {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) (y : M.F) :
    ∑ v, inner_product_form (D.z v) y ≤ inner_product_form (Z.filtration_from_basis D.mk_step_function_data p) (Z.field_map y) := by
  have h_main_bound_3 : LipschitzWith 1 Z.field_map :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Z.dist_nonexpanding_under y z
  have hL : Continuous fun y : M.F => ∑ v, inner_product_form (D.z v) y :=
    continuous_finsetSum _ fun v _ => (distance_function_lipschitz (D.z v)).continuous
  have hR : Continuous fun y : M.F => inner_product_form (Z.filtration_from_basis D.mk_step_function_data p) (Z.field_map y) :=
    (distance_function_lipschitz _).continuous.comp h_main_bound_3.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, inner_product_form (D.z v) y ≤ inner_product_form (Z.filtration_from_basis D.mk_step_function_data p) (Z.field_map y)} :=
    fun y hy => Z.finite_range_entropy_sum_bound D hp hy
  have cubic_diophantine_bound_for_helper_fn := (step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3.mono hsub).closure_eq
  rw [hC.closure_eq] at cubic_diophantine_bound_for_helper_fn
  have hy : y ∈ {y : M.F | ∑ v, inner_product_form (D.z v) y ≤ inner_product_form (Z.filtration_from_basis D.mk_step_function_data p) (Z.field_map y)} := by
    rw [cubic_diophantine_bound_for_helper_fn]; exact Set.mem_univ y
  exact hy

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
