module
public import Proofs.galois_ideal_short_vector
import Proofs.matrix_map_height_identities
import Proofs.step_integral_lattice
import Proofs.step_integral_minimizer
import Proofs.step_function_lattice_metric
import Proofs.joint_measure_shifts
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds
import Proofs.sup_convolution_approximation
import Proofs.ultrafilter_limit_coupling
import Proofs.step_function_discretization
import Proofs.subobject_sup_inf_closure
import Proofs.ball_truncation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.submodule_measure_validity
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

section Basic
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem sub_unit_trivial : lift_sum_formula (h.W.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass

theorem top_submodule_is_valid : h.W.sub_module_closure_inductive (⊤ : h.W.M.Sub Unit) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen h.W.top_in

theorem bot_submodule_is_valid : h.W.sub_module_closure_inductive (⊥ : h.W.M.Sub Unit) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit

theorem stepwise_validity_transfer (hy : h.finite_step_range_condition y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.finite_step_range_condition w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact Set.mem_insert _ _
    · rw [e]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [← e]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  · rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact top_submodule_is_valid h
    · rw [e]; exact bot_submodule_is_valid h
    · rw [← e]; exact hy.2 b

theorem zero_function_is_valid : h.finite_step_range_condition (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton (⊥ : h.W.M.Sub Unit)).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs
    · exact top_submodule_is_valid h
    · exact bot_submodule_is_valid h

theorem valid_implies_integrable_step (hy : h.finite_step_range_condition y) : Integrable fun a => h.normalized_degree (y.step a) := by
  exact step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable hy.1 (fun S => h.normalized_degree S) h.height_bot_submodule_zero h.height_top_submodule_zero

theorem functional_nonneg (hy : h.finite_step_range_condition y) : 0 ≤ h.conductor_sum y := by
  unfold Ext.conductor_sum
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.nonpositive_under_condition _ (hy.2 a)

theorem functional_zero : h.conductor_sum 0 = 0 := by
  have e : ∀ a, h.normalized_degree ((0 : h.W.M.F).step a) = 0 := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs
    · exact h.height_top_submodule_zero
    · exact h.height_bot_submodule_zero
  simp [Ext.conductor_sum, e]

theorem functional_invariant_under_W (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hy : h.finite_step_range_condition y) : h.conductor_sum (h.W.map_submodule_by_linear g y) = h.conductor_sum y := by
  unfold Ext.conductor_sum
  congr 2
  funext a
  rw [h.W.step_commutes_with_group_action_admissible_group_action]
  exact h.submodule_rank_group_action_invariant g _ (hy.2 a)

theorem measure_scales_under_smul (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.conductor_sum ((ξ • y).translate_step c) = ξ * h.conductor_sum y := by
  unfold Ext.conductor_sum
  by_cases hξ : ξ = 0
  · subst hξ
    have e : ∀ a, h.normalized_degree ((((0 : ℝ≥0) • y).translate_step c).step a) = 0 := fun a => by
      rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_zero_const, ← step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs
      · exact h.height_top_submodule_zero
      · exact h.height_bot_submodule_zero
    simp only [e, integral_zero, neg_zero, NNReal.coe_zero, zero_mul]
  · have e : ∀ a, h.normalized_degree (((ξ • y).translate_step c).step a) = h.normalized_degree (y.step ((a - c) / ξ)) := fun a => by
      rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ]
    simp only [e]
    rw [integral_sub_right_eq_self (fun b => h.normalized_degree (y.step (b / ξ))) c, Measure.integral_comp_div
      (fun b => h.normalized_degree (y.step b)) (ξ : ℝ)]
    simp only [NNReal.abs_eq, smul_eq_mul, mul_neg]

theorem admissible_under_W_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (h.W.map_submodule_by_linear g y) := by
  refine ⟨(hy.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨y.step a, ⟨a, rfl⟩, (h.W.step_commutes_with_group_action_admissible_group_action g y a).symm⟩
  · rw [h.W.step_commutes_with_group_action_admissible_group_action]; exact (hy.2 a).multiplicative_action_instance g

theorem smul_trunc_preserves_validity (ξ : ℝ≥0) (c : ℝ) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition ((ξ • y).translate_step c) := by
  refine stepwise_validity_transfer h hy fun a => ?_
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_zero_const, ← step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem admissible_under_perturbation {δ θ : ℝ} (hδ : 0 < δ) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (y.quantize_step δ θ hδ) := by
  refine stepwise_validity_transfer h hy fun a => ?_
  rw [step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem field_ext_rat_closed_under_add_nnreal (a : ℝ≥0) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (y.is_rat_trunc a) := by
  refine stepwise_validity_transfer h hy fun b => ?_
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem subadditivity_of_evaluation (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) : h.finite_step_range_condition (y ⊞₂ z) := by
  exact ⟨step_function_structure_entropy_decomposition_determinant.step_range_finite_of_addition hy.1 hz.1, step_function_structure_entropy_decomposition_determinant.step_of_addition_in_closed_set (𝒟 := {U | h.W.sub_module_closure_inductive U})
    (fun s hs hsub => finite_strict_complete_distance.sup_closed_under_property hs hsub) (fun s hs hsub => finite_strict_complete_distance.inf_closed_under_property hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem norm_of_trunc_le (hy : h.finite_step_range_condition y) (a : ℝ≥0) : h.conductor_sum (y.is_rat_trunc a) ≤ h.conductor_sum y := by
  unfold Ext.conductor_sum
  rw [neg_le_neg_iff]
  refine integral_mono (valid_implies_integrable_step h hy) (valid_implies_integrable_step h (field_ext_rat_closed_under_add_nnreal h a hy)) fun b => ?_
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · rw [h.height_top_submodule_zero]; exact h.nonpositive_under_condition _ (hy.2 b)
  · exact le_rfl
  · rw [h.height_bot_submodule_zero]; exact h.nonpositive_under_condition _ (hy.2 b)

theorem exists_depth_n_exact_extension (hy : h.finite_step_range_condition y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.conductor_sum (y.quantize_step δ θ hδ) ≤ h.conductor_sum y := by
  obtain ⟨θ, hθ, hle⟩ := step_function_structure_entropy_decomposition_determinant.exists_theta_reducing_integral hy.1 hδ (fun S => -h.normalized_degree S) (by simp [h.height_bot_submodule_zero])
    (by simp [h.height_top_submodule_zero]) (fun a => neg_nonneg.2 (h.nonpositive_under_condition _ (hy.2 a)))
  refine ⟨θ, hθ, ?_⟩
  simpa only [Ext.conductor_sum, integral_neg, neg_le_neg_iff] using hle

theorem norm_of_shift_eq (c : ℝ) (y : h.W.M.F) : h.conductor_sum (y.translate_step c) = h.conductor_sum y := by
  simpa using measure_scales_under_smul h 1 c y

theorem scalar_mul_preserves_property_norm_topology_distance (c : ℝ) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (y.translate_step c) := by
  simpa using smul_trunc_preserves_validity h 1 c hy

theorem action_preserves_rat_bound (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {R : ℝ} (hy : step_function_threshold_probabilistic_independence_bounds y R) : step_function_threshold_probabilistic_independence_bounds (h.W.map_submodule_by_linear g y) R := by
  refine ⟨by rw [h.W.step_commutes_with_group_action_admissible_group_action, hy.1]; simp, fun a ha => by rw [h.W.step_commutes_with_group_action_admissible_group_action, hy.2 a ha]; simp⟩

end Basic

section Rat
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {y z : h.W.M.F} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := by
  exact ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem integrable_zero_2 : h.IsRat 0 0 0 := by
  refine ⟨zero_function_is_valid h, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, ⟨by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset], fun a ha => ?_⟩, (functional_zero h).le⟩
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_neg (not_le.2 ha)]

theorem map_submodule_by_linear (hr : h.IsRat y R B) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : h.IsRat (h.W.map_submodule_by_linear g y) R B := by
  refine ⟨admissible_under_W_action h g hr.fin, ?_, action_preserves_rat_bound h g hr.range, ?_⟩
  · rw [h.W.invariant_under_group_action_admissible_group_action_2]; exact hr.mean
  · rw [functional_invariant_under_W h g hr.fin]; exact hr.ht

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := by
  refine ⟨by simpa using smul_trunc_preserves_validity h c 0 hr.fin, ?_, hr.range.smul c, ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hr.mean, mul_zero]
  · have e := measure_scales_under_smul h c 0 y
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hr.ht c.2

theorem is_rat_of (hy : h.finite_step_range_condition y) (hR : step_function_threshold_probabilistic_independence_bounds y R) : h.IsRat y.is_rat_of (R + |y.step_mean|) (h.conductor_sum y) := by
  have hr := hR.translate_step (-y.step_mean)
  rw [abs_neg] at hr
  exact ⟨scalar_mul_preserves_property_norm_topology_distance h _ hy, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (sub_unit_trivial h) y, hr, (norm_of_shift_eq h _ y).le⟩

theorem is_rat_trunc (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.is_rat_trunc a).is_rat_of (a + |(y.is_rat_trunc a).step_mean|) B := by
  exact mono (is_rat_of (field_ext_rat_closed_under_add_nnreal h a hr.fin) (trunc_satisfies_truncation_predicate a y)) le_rfl ((norm_of_trunc_le h hr.fin a).trans hr.ht)

theorem quantize_step (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.finite_step_range_condition w ∧ step_function_periodic_bounded w δ R' ∧ h.conductor_sum w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.step_mean| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := exists_depth_n_exact_extension h hr.fin hδ
  have hm := sub_unit_trivial h
  have hW : y.bounded_support_step R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hr.range.1] at e
    exact top_unique e, hr.range.2⟩
  have hM := step_function_structure_entropy_decomposition_determinant.step_property_shifted_by_theta hδ hW hθ
  set r := y.quantize_step δ θ hδ
  refine ⟨r.translate_step (-θ), scalar_mul_preserves_property_norm_topology_distance h _ (admissible_under_perturbation h hδ hr.fin), ⟨hM.1, ?_⟩, ?_, ?_, ?_⟩
  · exact step_function_threshold_probabilistic_independence_bounds.mono ⟨hM.2.1, hM.2.2⟩ hR
  · rw [norm_of_shift_eq]; exact hle.trans hr.ht
  · have d1 := ultrafilter_limit_structure.lipschitz_bound_on_translation r (-θ) 0
    have d2 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta hδ y (θ := θ)
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.translate_step (-θ)) r y
    rw [dist_comm r y] at this
    have h_theta_4 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith
  · have d1 := ultrafilter_limit_structure.lipschitz_bound_on_translation r (-θ) 0
    have d2 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta hδ y (θ := θ)
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.translate_step (-θ)) r y
    rw [dist_comm r y] at this
    have h_theta_4 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    have e := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm (r.translate_step (-θ)) y
    rw [hr.mean, sub_zero] at e
    linarith

end Rat

end additive_combinatorics_sieve.Field.submodule_measure_validity
