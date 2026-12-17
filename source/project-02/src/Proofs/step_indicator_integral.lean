module

public import Proofs.shift_measure_integrability
public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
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

theorem left_limit_continuity_of_step_function (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => inner_product_form (is_unit_of_is_unit_submodule (x.step b)) y) (𝓝[<] a) (𝓝 (inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y)) :=
  ((inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_left y)).tendsto _).comp (step_embedding_left_continuous_orthogonal_pair_lattice_steps_2 x a)

theorem left_limit_continuity_of_val_step (S : L) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [pairing_of_L_eq_inf_val, inf_comm S] using left_limit_continuity_of_step_function x (is_unit_of_is_unit_submodule S) a

theorem le_of_tendsto_left {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem eq_at_point_of_ae_eq_left_continuous {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_tendsto_left (ae.mono fun _ h _ => h.le) hf hg) (le_of_tendsto_left (ae.mono fun _ h _ => h.ge) hg hf)

theorem ae_eq_of_integral_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem integral_formula_for {deg : L → ℝ} {x : step_function_structure_entropy_decomposition_determinant L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    degree_integral_orthogonal_pair_lattice_steps deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, degree_integral_orthogonal_pair_lattice_steps]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem inner_top_eq (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (is_unit_of_is_unit_submodule ⊤) x = x.step_mean := by rw [step_fun_top_equals_const_one, pairing_const_left, one_mul]

theorem eval_as_supremum (z x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form z x = degree_integral_orthogonal_pair_lattice_steps (fun S => inner_product_form (is_unit_of_is_unit_submodule S) x) z := by
  rw [integral_formula_for] <;> simp only [inner_top_eq]
  exacts [bilinear_form_integral_formula z x, step_difference_integrable_orthogonal_pair_lattice_steps_2 z x]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
