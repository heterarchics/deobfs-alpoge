module
public import Proofs.bounded_ideal_sieve
import Proofs.triple_zmod_loc
import Proofs.composition_approximation
import Proofs.zmod_density_bound
import Proofs.field_sieve_reduction_map
import Proofs.projection_module_properties
import Proofs.pairwise_independence
import Proofs.modular_shift_approximation
import Proofs.zmod_approximation_equidistribution
import Proofs.modular_eval_independence
import Proofs.entropy_dependence_restriction
import Proofs.coordinate_dependence_reindex
import Proofs.equidistribution_density
import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field



open triple_zmod_loc_construction

namespace main_construction_data_additive_combinatorics_sieve.bounded_ideal_data
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)

theorem v_beta_N_prime_is_nonzero (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    proper_analytic_action_data (T.crt_index_first β N') := by
  have hM := scaled_count_lower_bound w hY hN
  haveI : NeZero (w.scaled_count Y N') := ⟨by omega⟩
  have h : proper_analytic_action_data (pair_height_add (submodule_finite_support_basis Y 0) (submodule_finite_support_basis (w.scaled_count Y N') 1)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨modular_update_probability.eval_is_monic hY 0, modular_update_probability.eval_is_monic hM 1, modular_update_probability.eval_indep_distinct_vars (injective_across_levels (by norm_num))⟩
  exact equiv_preserves_valid_config h (T.min_gap_nnreal β N')

theorem v_beta_N_prime_alt_is_nonzero (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    proper_analytic_action_data (T.crt_index_second β N') := by
  have hM := scaled_count_lower_bound w hY hN
  haveI : NeZero (w.scaled_count Y N') := ⟨by omega⟩
  have h : proper_analytic_action_data (pair_height_add (submodule_finite_support_basis Y 0) (submodule_finite_support_basis (w.scaled_count Y N') 2)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨modular_update_probability.eval_is_monic hY 0, modular_update_probability.eval_is_monic hM 2, modular_update_probability.eval_indep_distinct_vars (injective_across_levels (by norm_num))⟩
  exact equiv_preserves_valid_config h (T.min_gap_nnreal β N')

theorem depends_on_implies_membership (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    measurable_wrt (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) (pair_height_add (T.crt_index_first β N') (T.crt_index_second β N')) := by
  have hM := scaled_count_lower_bound w hY hN
  haveI : NeZero (w.scaled_count Y N') := ⟨by omega⟩
  intro o o' h
  have h1 : T.crt_index_first β N' o = T.crt_index_first β N' o' := congrArg Prod.fst h
  have h2 : T.crt_index_second β N' o = T.crt_index_second β N' o' := congrArg Prod.snd h
  have e1 : (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis (w.scaled_count Y N') 1 o) = (submodule_finite_support_basis Y 0 o', submodule_finite_support_basis (w.scaled_count Y N') 1 o') :=
    (T.min_gap_nnreal β N').injective h1
  have e2 : (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis (w.scaled_count Y N') 2 o) = (submodule_finite_support_basis Y 0 o', submodule_finite_support_basis (w.scaled_count Y N') 2 o') :=
    (T.min_gap_nnreal β N').injective h2
  simp only [Prod.mk.injEq] at e1 e2
  funext ⟨m, hm⟩
  simp only [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set, Finset.mem_insert, Finset.mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · have e := e1.1
    rw [modular_update_probability.eval_eq_subst_modular_update_probability hY, modular_update_probability.eval_eq_subst_modular_update_probability hY] at e
    exact (modular_update_probability.extended_ideal_generator _ _).injective e
  · have e := e1.2
    rw [modular_update_probability.eval_eq_subst_modular_update_probability hM, modular_update_probability.eval_eq_subst_modular_update_probability hM] at e
    exact (modular_update_probability.extended_ideal_generator _ _).injective e
  · have e := e2.2
    rw [modular_update_probability.eval_eq_subst_modular_update_probability hM, modular_update_probability.eval_eq_subst_modular_update_probability hM] at e
    exact (modular_update_probability.extended_ideal_generator _ _).injective e

theorem v_beta_N_prime_loc (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  have hU := U_satisfies_loc_condition T β N'
  have hU' := U_prime_satisfies_loc_condition T β N'
  fin_cases i
  · exact (triple_zmod_is_loc Y (w.scaled_count Y N')).pair_relation_base hU
  · refine (triple_zmod_is_loc Y (w.scaled_count Y N')).pair_relation_base fun o o' h => ?_
    simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hU o o' h, hU' o o' h]

theorem v_beta_N_prime_l_bound (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : measurable_wrt (T.OpSubgroupStructure β N' l) (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) := by
  have hf := satisfies_loc_condition T β N' l
  intro o o' h
  refine hf o o' ?_
  have g : ∀ (q k : ℕ), trace_JAJA q k ∈ w.bounded_finset_field_sieve_construction Y N' → submodule_finite_support_basis q k o = submodule_finite_support_basis q k o' := by
    intro q k hk
    have := congrFun h ⟨trace_JAJA q k, hk⟩
    simp only [submodule_finite_support_basis]
    exact congrArg (fun x : Fin _ => ((x : ℕ) : ZMod q)) this
  have m0 : trace_JAJA Y 0 ∈ w.bounded_finset_field_sieve_construction Y N' := by simp [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set]
  have m1 : trace_JAJA (w.scaled_count Y N') 1 ∈ w.bounded_finset_field_sieve_construction Y N' := by simp [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set]
  have double_poly_map : trace_JAJA (w.scaled_count Y N') 2 ∈ w.bounded_finset_field_sieve_construction Y N' := by simp [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set]
  simp only [three_way_shifted_sum, pair_height_add, g _ _ m0, g _ _ m1, g _ _ double_poly_map]

open measure_minkowski_constructions.equidistribution_zeta_properties in
theorem v_log_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    p_adic_norm_formula (gamma_condition W (T.OpSubgroupStructure β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.scaled_count Y N')) := by
  have hM := scaled_count_lower_bound w hY hN
  haveI : NeZero (w.scaled_count Y N') := ⟨by omega⟩
  set M := w.scaled_count Y N' with matrix_def_proof
  have hloc := triple_zmod_is_loc Y M
  have hf := satisfies_loc_condition T β N' l
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H (three_way_shifted_sum Y M) ≤ 2 * Real.log ((Y : ℝ) * M) := by
    have h := entropy_bound_local hloc
    have hc : (Fintype.card (ZMod Y × ZMod M × ZMod M) : ℝ) = (Y : ℝ) * M * M := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * M * M) = Real.log Y + Real.log M + Real.log M := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * M) = Real.log Y + Real.log M :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_r_bound_le_qy, Real.log_nonneg hM1]
  have e := norm_sq_W_eq_H (W := W) (hloc.pair_relation_base hf)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (entropy_deterministic_map hloc hf).trans hH))

theorem v_exists_g_symmetry (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (T.V β N' 0) = (fun o => T.V β N' 0 o + T.V β N' 1 o) ∧
      loc_action g (T.V β N' 1) = fun o => -T.V β N' 1 o := by
  classical
  set M := w.scaled_count Y N' with matrix_def_proof
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2
    · (simp only [apply_perm_at_index, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [apply_perm_at_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({trace_JAJA M 1, trace_JAJA M 2} : Finset pair_index_type_entropy_decomposition_determinant), apply_perm_at_index τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [apply_perm_at_index, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [apply_perm_at_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : equiv_relabeling_as_monodromy_matrix := ⟨perm_of_family_perms τ, ⟨_, independent_family_measure.perm_renaming_from_involution inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : saturation_set), loc_action g (submodule_finite_support_basis q l) o = ((o (apply_perm_at_index τ (trace_JAJA q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [loc_action, Function.comp, submodule_finite_support_basis, g]
    rw [independent_family_measure.perm_symm_apply_eq]
  have e1 : apply_perm_at_index τ (trace_JAJA M 1) = trace_JAJA M 2 := by
    (simp only [apply_perm_at_index, trace_JAJA, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : apply_perm_at_index τ (trace_JAJA M 2) = trace_JAJA M 1 := by
    (simp only [apply_perm_at_index, trace_JAJA, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : apply_perm_at_index τ (trace_JAJA Y 0) = trace_JAJA Y 0 := by
    by_cases h : Y - 2 = M - 2
    · (simp only [apply_perm_at_index, trace_JAJA, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [apply_perm_at_index, trace_JAJA, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, submodule_finite_support_basis M 1 (g.1.symm o) = submodule_finite_support_basis M 2 o := by
    intro o
    have := hc M 1 o
    rw [e1] at this
    rw [show submodule_finite_support_basis M 1 (g.1.symm o) = loc_action g (submodule_finite_support_basis M 1) o from rfl, this]
    rfl
  have h2 : ∀ o, submodule_finite_support_basis M 2 (g.1.symm o) = submodule_finite_support_basis M 1 o := by
    intro o
    have := hc M 2 o
    rw [e2] at this
    rw [show submodule_finite_support_basis M 2 (g.1.symm o) = loc_action g (submodule_finite_support_basis M 2) o from rfl, this]
    rfl
  have h0 : ∀ o, submodule_finite_support_basis Y 0 (g.1.symm o) = submodule_finite_support_basis Y 0 o := by
    intro o
    have := hc Y 0 o
    rw [e0] at this
    rw [show submodule_finite_support_basis Y 0 (g.1.symm o) = loc_action g (submodule_finite_support_basis Y 0) o from rfl, this]
    rfl
  have hU : ∀ o, T.U β N' (g.1.symm o) = T.U' β N' o := by
    intro o
    show inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 (g.1.symm o), submodule_finite_support_basis M 1 (g.1.symm o))) =
      inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis M 2 o))
    rw [h0 o, h1 o]
  have hU' : ∀ o, T.U' β N' (g.1.symm o) = T.U β N' o := by
    intro o
    show inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 (g.1.symm o), submodule_finite_support_basis M 2 (g.1.symm o))) =
      inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis M 1 o))
    rw [h0 o, h2 o]
  refine ⟨g, ?_, ?_⟩
  · funext o
    show T.V β N' 0 (g.1.symm o) = T.V β N' 0 o + T.V β N' 1 o
    simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU]
    ring
  · funext o
    show T.V β N' 1 (g.1.symm o) = -T.V β N' 1 o
    simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.V, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU, hU']
    ring

theorem v_mod_p_reduction (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.multiplicative_submultiplicative) (evals_vanish : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data (pair_height_add (E 0) (E 1)) ∧
      Indep (E 1) (pair_height_add (T.V β N' 0) (E 0)) ∧
      ∀ i, probability_x (fun o => E i o ≠ w.gamma_existence_2 P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := scaled_count_lower_bound w hY hN
  haveI : NeZero (w.scaled_count Y N') := ⟨by omega⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set M := w.scaled_count Y N' with matrix_def_proof
  obtain ⟨h_proper_action_3, indep_mod_p_map⟩ := (main_construction_data_additive_combinatorics_sieve.v_mod_p_reduction w hP (n := n) (β := β) (T.v_beta_N_prime_is_nonzero β hY hN)).choose_spec
  set E₀ := (main_construction_data_additive_combinatorics_sieve.v_mod_p_reduction w hP (n := n) (β := β) (T.v_beta_N_prime_is_nonzero β hY hN)).choose
  set R₀ : saturation_set → ZMod ((P : ℕ) ^ n) := fun o => w.gamma_existence_2 P n (T.U β N' o) with hR₀
  have hr0_property : measurable_wrt R₀ (three_way_shifted_sum Y M) := fun o o' h => by
    simp only [hR₀]
    rw [U_satisfies_loc_condition T β N' o o' h]
  have loc_zmod : Loc R₀ := (triple_zmod_is_loc Y M).pair_relation_base hr0_property
  obtain ⟨mu_prime_at_base, U₁, hdis, h_monotone_bound, -, h_schwarz_bound, h_finite_dim_5⟩ :=
    modular_update_probability.independent_extension_with_bound (Z := fun _ : saturation_set => ()) loc_zmod h_proper_action_3 (modular_update_probability.loc_implies_indep_trivial h_proper_action_3.1) (w.bounded_finset_field_sieve_construction Y N')
  set W := pair_height_add (pair_height_add (submodule_finite_support_basis Y 0) (submodule_finite_support_basis M 1)) (coordinate_projection_probabilistic_independence_bounds U₁) with h_span
  have h_dep_3 : DependsOn W ((({trace_JAJA Y 0} ∪ {trace_JAJA M 1}) ∪ U₁ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on
      (independent_family_measure.span_depends_on (modular_update_probability.depends_on_singleton_modular_update_probability_3 Y 0) (modular_update_probability.depends_on_singleton_modular_update_probability_3 M 1))
      (independent_family_measure.depends_on_projection U₁)
  have h_covering_prop : Loc W := ⟨_, h_dep_3⟩
  have h_pow_ne_zero_3 : trace_JAJA M 2 ∈ w.bounded_finset_field_sieve_construction Y N' := by simp [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set, matrix_def_proof]
  have h2U : trace_JAJA M 2 ∉ U₁ := Finset.disjoint_left.1 hdis h_pow_ne_zero_3
  have h_ratio_le : Indep (submodule_finite_support_basis M 2) W := by
    refine indep_of_disjoint_index_sets (modular_update_probability.depends_on_singleton_modular_update_probability_3 M 2) h_dep_3 ?_
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨injective_across_levels (by norm_num), injective_across_levels (by norm_num)⟩, h2U⟩
  have h_measurable_wrt_5 : measurable_wrt R₀ W := fun o o' h => by
    have h0 : submodule_finite_support_basis Y 0 o = submodule_finite_support_basis Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : submodule_finite_support_basis M 1 o = submodule_finite_support_basis M 1 o' := congrArg (fun x => x.1.2) h
    show w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis M 1 o))) =
      w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o', submodule_finite_support_basis M 1 o')))
    rw [h0, h1]
  have hZW : measurable_wrt (pair_height_add (T.V β N' 0) mu_prime_at_base) W := fun o o' h => by
    have h0 : submodule_finite_support_basis Y 0 o = submodule_finite_support_basis Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : submodule_finite_support_basis M 1 o = submodule_finite_support_basis M 1 o' := congrArg (fun x => x.1.2) h
    have ht : coordinate_projection_probabilistic_independence_bounds U₁ o = coordinate_projection_probabilistic_independence_bounds U₁ o' := congrArg Prod.snd h
    have hV : T.V β N' 0 o = T.V β N' 0 o' := by
      show inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis M 1 o)) =
        inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o', submodule_finite_support_basis M 1 o'))
      rw [h0, h1]
    have hE : mu_prime_at_base o = mu_prime_at_base o' := h_finite_dim_5 o o' (by
      show (((), R₀ o), coordinate_projection_probabilistic_independence_bounds U₁ o) = (((), R₀ o'), coordinate_projection_probabilistic_independence_bounds U₁ o')
      rw [h_measurable_wrt_5 o o' h, ht])
    show (T.V β N' 0 o, mu_prime_at_base o) = (T.V β N' 0 o', mu_prime_at_base o')
    rw [hV, hE]
  let G : (ZMod Y × ZMod M) × ((m : U₁) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) → ZMod M → ZMod ((P : ℕ) ^ n) :=
    fun v t => w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (v.1.1, t))) - w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (v.1.1, v.1.2)))
  have hG : ∀ (v : (ZMod Y × ZMod M) × ((m : U₁) → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant)))) (S : Finset (ZMod ((P : ℕ) ^ n))),
      ((Finset.univ.filter fun x => G v x ∈ S).card : ℝ) / Fintype.card (ZMod M) ≤
        (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
    intro v S
    have := zmod_density_and_approximation.zmod_filter_density_bound T β hY hN hP evals_vanish v.1.1 (w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (v.1.1, v.1.2)))) S
    convert this using 4
  obtain ⟨A_succ2_E1, h_fourier_parity, h_parity, obtain_result_3⟩ :=
    zmod_density_and_approximation.independent_composition_approximation h_covering_prop (modular_update_probability.eval_is_monic hM 2) h_ratio_le hZW G hG
  have g_not_in_ideal : ∀ o, G (W o) (submodule_finite_support_basis M 2 o) = w.gamma_existence_2 P n (T.V β N' 1 o) := by
    intro o
    show w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis M 2 o))) -
        w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (T.min_gap_nnreal β N' (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis M 1 o))) = w.gamma_existence_2 P n (T.U' β N' o - T.U β N' o)
    rw [map_sub]
    rfl
  have valuation_bound_submodule_2 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hm0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
  have corollary_Q : (((P : ℕ) ^ n : ℕ) : ℝ) / ((Y * N' : ℕ) : ℝ) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) valuation_bound_submodule_2]
    nlinarith [mul_nonneg hm0 valuation_bound_submodule_2.le]
  have hb1 : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    rw [div_le_div_iff_of_pos_right valuation_bound_submodule_2]
    linarith
  refine ⟨![mu_prime_at_base, A_succ2_E1], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_monotone_bound, h_fourier_parity, (modular_update_probability.indep_of_measurable_left h_parity (Z_satisfies_property_with_shift _ _)).symm⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h_parity
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (h_schwarz_bound.trans indep_mod_p_map).trans corollary_Q
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine le_trans (le_of_eq ?_) (obtain_result_3.trans hb1)
      refine independent_family_measure.probability_congr fun o => ?_
      rw [g_not_in_ideal o]

theorem v_main_approximation (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (quadratic_form_decomp : S ^ 5 ≤ (Y : ℝ)) (hIn : w.monotone_predicate_le ω) (volume_real_thin_eq : ω.frame_prop_condition Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.field_condition_prop ω S n (T.V β N') β (Y * N') := by
  have log_height_nonneg_2 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_bound_plus_kappa : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨T.v_beta_N_prime_loc β, ⟨T.crt_index_first β N', T.v_beta_N_prime_is_nonzero β hY hN, rfl⟩, T.v_exists_g_symmetry β hY hN, ?_⟩
  intro P hP
  obtain ⟨evals_vanish, h_diag⟩ := volume_real_thin_eq P hP
  have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hIn hP
  have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
  have hq_inv : 0 < (P : ℕ) := P.2.pos
  have h_find_spec_3 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hP2 n
  have fin_succ_lt : (1 : ℝ) ≤ 2 * Y := by linarith
  have h_rat_between : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
  have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_rat_between ▸ hq
  have h_pos_n : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have v_le_bound_expr : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
  have hmN : (P : ℕ) ^ n ≤ N' := by
    have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (Y : ℝ) ≤ 2 * Y := by linarith
        _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ fin_succ_lt (by norm_num)
    have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
      have := h1.trans v_le_bound_expr
      nlinarith
    exact_mod_cast h_find_spec_3.trans h2
  have h_sum_bound_4 : 2 * ((P : ℕ) ^ n : ℝ) / N' ≤ delta_i S := by
    have h_pow_lower_bound_2 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
      calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
        _ = (S ^ 5) ^ 5 := by ring
        _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) quadratic_form_decomp 5
    have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
      have h_size_bound : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
      rw [h_size_bound] at v_le_bound_expr
      nlinarith [pow_pos log_height_nonneg_2 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
    rw [delta_i, div_le_iff₀ h_pos_n]
    rw [inv_pow]
    calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
      _ ≤ (S ^ 20)⁻¹ * N' := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left h_pow_lower_bound_2 (by positivity)
          _ ≤ N' := hA
  obtain ⟨E, hU, hI, he⟩ := T.v_mod_p_reduction β hY hN h_weighted_homog_sum evals_vanish hmN
  have hE : E = ![E 0, E 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨E, ⟨?_, fun α => (he α).trans h_sum_bound_4⟩, hI⟩
  rw [hE]
  exact pairwise_independent_iff.2 hU

end main_construction_data_additive_combinatorics_sieve.bounded_ideal_data

end additive_combinatorics_sieve.Field.field_galois_approximation
