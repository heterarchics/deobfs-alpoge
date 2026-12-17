module

public import Proofs.step_indicator_integral
public import Proofs.convex_projection_geometry

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem eval_sup_inf_subadditive (x : step_function_structure_entropy_decomposition_determinant L) (S T : L) :
    inner_product_form (is_unit_of_is_unit_submodule S) x + inner_product_form (is_unit_of_is_unit_submodule T) x ≤ inner_product_form (is_unit_of_is_unit_submodule (S ⊔ T)) x + inner_product_form (is_unit_of_is_unit_submodule (S ⊓ T)) x := by
  have int := fun U => meet_val_integrable U x
  simp only [meet_val_integral_formula]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := valued_lattice.val_meet_sum_ineq (x.step a) S T
  have h₂ := valued_lattice.val_add_lattice S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem distance_equals_sqrt_product_poly_erase (S T : L) : dist (is_unit_of_is_unit_submodule S) (is_unit_of_is_unit_submodule T) = √(valued_lattice.join_meet_val_diff S T) := by
  rw [← squared_distance_equals_bilinear_form, Real.sqrt_sq dist_nonneg]

theorem eval_lipschitz_bound_orthogonal_pair_lattice_steps_2 (S T : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    |inner_product_form (is_unit_of_is_unit_submodule S) x - inner_product_form (is_unit_of_is_unit_submodule T) x| ≤ norm_from_origin x * √(valued_lattice.join_meet_val_diff S T) := by
  rw [dist_symm_normed_cone_structure _ x, dist_symm_normed_cone_structure _ x, ← distance_equals_sqrt_product_poly_erase]
  exact bregman_abs_lipschitz x _ _

private theorem step_monotonicity_helper (S : L) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (val_monotone_modular_lattice_metric_2 (inf_le_inf_left S (h a))) _

theorem valuation_monotone_in_argument (S : L) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : inner_product_form (is_unit_of_is_unit_submodule S) x ≤ inner_product_form (is_unit_of_is_unit_submodule S) y := by
  rw [meet_val_integral_formula, meet_val_integral_formula]
  exact integral_mono (meet_val_integrable S x) (meet_val_integrable S y) (step_monotonicity_helper S h)

theorem le_antisymm_via_norm {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) (hm : y.step_mean ≤ x.step_mean) : x = y := by
  rw [← inner_top_eq, ← inner_top_eq, meet_val_integral_formula, meet_val_integral_formula] at hm
  have ae := ae_eq_of_integral_le (meet_val_integrable ⊤ x) (meet_val_integrable ⊤ y)
    (.of_forall (step_monotonicity_helper ⊤ h)) hm
  refine eq_of_step_eq_on_dense (Measure.dense_of_ae ae) fun a ha => valued_lattice.val_antisymm (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem step_zero_optimality (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : inner_product_form (is_unit_of_is_unit_submodule S) x ≤ inner_product_form (is_unit_of_is_unit_submodule (x.step 0)) x ∧
    (inner_product_form (is_unit_of_is_unit_submodule (x.step 0)) x ≤ inner_product_form (is_unit_of_is_unit_submodule S) x → S ≤ x.step 0) := by
  have int := fun U => meet_val_integrable U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (val_monotone_modular_lattice_metric_2 inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (val_monotone_modular_lattice_metric_2 inf_le_right) _
  simp only [meet_val_integral_formula]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := ae_eq_of_integral_le (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (valued_lattice.le_of_rel_nonpos_modular_lattice_metric_2 (by rw [valued_lattice.rel]; linarith)).trans (x.anti hbc.le)

theorem step_optimality_condition (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) (S : L) :
    inner_product_form (is_unit_of_is_unit_submodule S) x - a * val S ≤ inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x - a * val (x.step a) ∧
    (inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x - a * val (x.step a) ≤ inner_product_form (is_unit_of_is_unit_submodule S) x - a * val S → S ≤ x.step a) := by
  simpa only [pairing_add_const_left, mass_of_L_eq_val, shift_step_eq_translate, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    step_zero_optimality (x.is_unit_translation (-a)) S

theorem integral_max_inequality {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, 0 ≤ inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.C_measure_equals ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).C_measure_equals := by
  have is_step_fn_2 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (joint_step_measure x y) :=
    ((pair_fst_integrable x y).sub (integrable_const c)).pos_part
  have h_integrable_sq_error : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (joint_step_measure x y) :=
    ((pair_snd_integrable x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have z3_satisfies_property_R1 : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (joint_step_measure x y) :=
    (((pair_fst_integrable x y).add (pair_snd_integrable x y)).sub (integrable_const c)).pos_part
  rw [sup_convolution_vdistribution_formula, ← coupling_fst_map_eq x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [pairing_step_integral, ← integral_add is_step_fn_2 h_integrable_sq_error]
  refine integral_mono (is_step_fn_2.add h_integrable_sq_error) z3_satisfies_property_R1 fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
