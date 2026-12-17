module

public import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

private def step_indicator_diff_orthogonal_pair_lattice_steps (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem step_indicator_diff_as_Ioc_indicators (s : ℝ) : step_indicator_diff_orthogonal_pair_lattice_steps s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_step_indicator_diff (s a : ℝ) : |step_indicator_diff_orthogonal_pair_lattice_steps s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem Ioc_indicator_integrable (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem Ioc_indicator_integral (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem step_indicator_diff_integrable_orthogonal_pair_lattice_steps (s : ℝ) : Integrable (step_indicator_diff_orthogonal_pair_lattice_steps s) := by
  rw [step_indicator_diff_as_Ioc_indicators]; exact (Ioc_indicator_integrable _ _).sub (Ioc_indicator_integrable _ _)

private theorem step_indicator_diff_integral_eq_s (s : ℝ) : ∫ a, step_indicator_diff_orthogonal_pair_lattice_steps s a = s := by
  rw [step_indicator_diff_as_Ioc_indicators, integral_sub (Ioc_indicator_integrable _ _) (Ioc_indicator_integrable _ _), Ioc_indicator_integral, Ioc_indicator_integral, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem abs_step_indicator_diff_integral (s : ℝ) : ∫ a, |step_indicator_diff_orthogonal_pair_lattice_steps s a| = |s| := by
  simp only [abs_step_indicator_diff]
  rw [integral_add (Ioc_indicator_integrable _ _) (Ioc_indicator_integrable _ _), Ioc_indicator_integral, Ioc_indicator_integral, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem product_integrability_step_weighted (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => step_indicator_diff_orthogonal_pair_lattice_steps q.1.1 q.2 * q.1.2) ((joint_step_measure x y).prod volume) := by
  have lp_element_measurable : Measurable fun q : (ℝ × ℝ) × ℝ => step_indicator_diff_orthogonal_pair_lattice_steps q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff lp_element_measurable.aestronglyMeasurable).2 ⟨.of_forall fun p => (step_indicator_diff_integrable_orthogonal_pair_lattice_steps p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, abs_step_indicator_diff_integral]
  simpa only [abs_mul] using (product_coord_integrable x y).abs

private theorem step_integral_representation_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y - (if a ≤ 0 then y.step_mean else 0) = ∫ p, step_indicator_diff_orthogonal_pair_lattice_steps p.1 a * p.2 ∂joint_step_measure x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (joint_step_measure x y) :=
    ((pair_snd_integrable x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [pairing_step_integral, y_mean_via_measure x y]
  split_ifs with h
  · rw [← integral_sub int (pair_snd_integrable x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, h])

theorem step_difference_integrable_orthogonal_pair_lattice_steps_2 (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable fun a => inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y - if a ≤ 0 then y.step_mean else 0 := by
  simp only [step_integral_representation_orthogonal_pair_lattice_steps]
  exact (product_integrability_step_weighted x y).integral_prod_right

theorem bilinear_form_integral_formula (x y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form x y = ∫ a, (inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y - if a ≤ 0 then y.step_mean else 0) := by
  simp only [step_integral_representation_orthogonal_pair_lattice_steps]
  rw [← integral_integral_swap (product_integrability_step_weighted x y), up_n_eq_low_iff]
  simp only [integral_mul_const, step_indicator_diff_integral_eq_s]

theorem meet_val_integrable (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [pairing_of_L_eq_inf_val, mass_of_L_eq_val, inf_comm S] using step_difference_integrable_orthogonal_pair_lattice_steps_2 x (is_unit_of_is_unit_submodule S)

theorem meet_val_integral_formula (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form (is_unit_of_is_unit_submodule S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [pairing_of_L_eq_inf_val, mass_of_L_eq_val, inf_comm S, dist_symm_normed_cone_structure x] using bilinear_form_integral_formula x (is_unit_of_is_unit_submodule S)

theorem squared_distance_equals_bilinear_form (S T : L) : dist (is_unit_of_is_unit_submodule S) (is_unit_of_is_unit_submodule T) ^ 2 = valued_lattice.join_meet_val_diff S T := by
  rw [dist_sq_formula_geodesic_square_embedding, norm_sq_of_L_eq_val, norm_sq_of_L_eq_val, pairing_of_L_eq_inf_val, valued_lattice.val_pair_formula]

theorem step_val_left_continuous_orthogonal_pair_lattice_steps_2 (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.C_measure_equals) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← real_icI_eq_val_step, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem step_embedding_left_continuous_orthogonal_pair_lattice_steps_2 (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => is_unit_of_is_unit_submodule (x.step b)) (𝓝[<] a) (𝓝 (is_unit_of_is_unit_submodule (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((step_val_left_continuous_orthogonal_pair_lattice_steps_2 x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← valued_lattice.dist_eq_rank_sub (x.anti (le_of_lt hb)), valued_lattice.dist_comm_modular_lattice_metric_2, ← squared_distance_equals_bilinear_form, Real.sqrt_sq dist_nonneg]

private theorem ae_zero_left_continuous_implies_zero_orthogonal_pair_lattice_steps_2 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! kernel_nonzero
  have := measure_mono_null (s := Ioo l a) (fun b hb => kernel_nonzero b hb) ae
  simp [hl.not_ge] at this

theorem additivity_preserved_under_step_shift {V y z : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form V (y ⊞₂ z) = inner_product_form V y + inner_product_form V z) (a : ℝ) :
    inner_product_form (is_unit_of_is_unit_submodule (V.step a)) (y ⊞₂ z) = inner_product_form (is_unit_of_is_unit_submodule (V.step a)) y + inner_product_form (is_unit_of_is_unit_submodule (V.step a)) z := by
  obtain ⟨bundle, h_bundle_exists⟩ : ∃ bundle : step_function_structure_entropy_decomposition_determinant L → ℝ → ℝ,
      ∀ w b, bundle w b = inner_product_form (is_unit_of_is_unit_submodule (V.step b)) w - if b ≤ 0 then w.step_mean else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (bundle w) := fun w => funext (h_bundle_exists w) ▸ step_difference_integrable_orthogonal_pair_lattice_steps_2 V w
  have eq : ∀ w, ∫ b, bundle w b = inner_product_form V w := fun w => by simp only [h_bundle_exists, ← bilinear_form_integral_formula]
  have split : ∀ b, bundle (y ⊞₂ z) b - (bundle y b + bundle z b) =
      inner_product_form (is_unit_of_is_unit_submodule (V.step b)) (y ⊞₂ z) - (inner_product_form (is_unit_of_is_unit_submodule (V.step b)) y + inner_product_form (is_unit_of_is_unit_submodule (V.step b)) z) := fun b => by
    simp only [h_bundle_exists, sup_additivity_of_v]
    split_ifs <;> ring
  have is_step_fn_2 : Integrable fun b => bundle y b + bundle z b := (int y).add (int z)
  have zero : ∫ b, (bundle (y ⊞₂ z) b - (bundle y b + bundle z b)) = 0 := by
    rw [integral_sub (int _) is_step_fn_2, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have h_integrable_sq_error : Integrable fun b => bundle (y ⊞₂ z) b - (bundle y b + bundle z b) := (int _).sub is_step_fn_2
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (inner_add_le_right _ y z)).trans_eq (split b).symm) h_integrable_sq_error).1 zero
  have cont : ∀ w : step_function_structure_entropy_decomposition_determinant L, Tendsto (fun b => inner_product_form (is_unit_of_is_unit_submodule (V.step b)) w) (𝓝[<] a) (𝓝 (inner_product_form (is_unit_of_is_unit_submodule (V.step a)) w)) :=
    fun w => ((inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_left w)).tendsto _).comp (step_embedding_left_continuous_orthogonal_pair_lattice_steps_2 V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (ae_zero_left_continuous_implies_zero_orthogonal_pair_lattice_steps_2 ae ((cont _).sub ((cont y).add (cont z))))

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
