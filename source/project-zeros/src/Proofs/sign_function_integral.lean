module

public import Proofs.step_function_integration

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

private def step_indicator_diff_orthogonal_pair_lattice_steps (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem eq_G_minus (s a : ℝ) :
    step_indicator_diff_orthogonal_pair_lattice_steps s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |step_indicator_diff_orthogonal_pair_lattice_steps s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem indicator_inv_integrable (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_eq_s (s : ℝ) : ∫ a, step_indicator_diff_orthogonal_pair_lattice_steps s a = s ∧ ∫ a, |step_indicator_diff_orthogonal_pair_lattice_steps s a| = |s| := by
  simp only [↓(eq_G_minus _ _).2, (eq_G_minus _ _).1,
    integral_sub (indicator_inv_integrable 0 s) (indicator_inv_integrable s 0),
    integral_add (indicator_inv_integrable 0 s) (indicator_inv_integrable s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem entropy_integrability (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => step_indicator_diff_orthogonal_pair_lattice_steps q.1.1 q.2 * q.1.2) ((joint_step_measure x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p => ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((indicator_inv_integrable 0 p.1).sub (indicator_inv_integrable p.1 0)).congr
      (.of_forall fun a => (eq_G_minus _ a).1.symm)).mul_const p.2
  refine (product_coords_integrable x y).norm.congr (.of_forall fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (integral_eq_s _).2]

private theorem inner_product_integral_step_formula (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    inner_product_form (of_submodule (x.step a)) y - (if a ≤ 0 then y.step_mean else 0) = ∫ p, step_indicator_diff_orthogonal_pair_lattice_steps p.1 a * p.2 ∂joint_step_measure x y := by
  have hi : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (joint_step_measure x y) :=
    (pair_snd_integrable x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p => by split_ifs <;> simp)
  rw [pairing_step_integral_formula]
  split_ifs with h
  on_goal 1 => rw [y_mean_via_measure x y, ← integral_sub hi (pair_snd_integrable x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p => by
    simp only [step_indicator_diff_orthogonal_pair_lattice_steps, h, ↓reduceIte]; split_ifs <;> ring)

theorem inner_product_step_integrable (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable fun a => inner_product_form (of_submodule (x.step a)) y - if a ≤ 0 then y.step_mean else 0 :=
  (entropy_integrability x y).integral_prod_right.congr (.of_forall fun a => (inner_product_integral_step_formula x y a).symm)

theorem pairing_integral_formula_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form x y = ∫ a, (inner_product_form (of_submodule (x.step a)) y - if a ≤ 0 then y.step_mean else 0) := by
  simp only [inner_product_integral_step_formula, invariant_x x y]
  rw [← integral_integral_swap (entropy_integrability x y)]
  simp only [integral_mul_const, (integral_eq_s _).1]

theorem lattice_meet_integrable (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [pairing_of_L_eq_inf_val, step_mean_eq_val, inf_comm] using inner_product_step_integrable x (of_submodule S)

theorem inner_product_step_of_set (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form (of_submodule S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure, pairing_integral_formula_orthogonal_pair_lattice_steps]
  simp only [pairing_of_L_eq_inf_val, step_mean_eq_val, inf_comm]

theorem dist_sq_eq_inner (S T : L) : dist (of_submodule S) (of_submodule T) ^ 2 = valued_lattice.D1_lt_d S T := by
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, step_second_moment_eq_val, step_second_moment_eq_val, pairing_of_L_eq_inf_val, valued_lattice.formula_modular_lattice_metric]

theorem step_val_left_continuous_dual_step_coupling_integrals (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have neighborhood_property_conclusion := valued_complete_lattice.val_iInf_isGLB (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at neighborhood_property_conclusion
  refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b (hb : b < a) =>
    hc.trans_le (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (x.anti hb.le)), fun c hc => ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := neighborhood_property_conclusion.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (x.anti hb.1.le)).trans_lt hb₀

theorem step_step_left_continuous (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => of_submodule (x.step b)) (𝓝[<] a) (𝓝 (of_submodule (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((step_val_left_continuous_dual_step_coupling_integrals x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  rw [← valued_lattice.dist_of_le (x.anti hb.le), valued_lattice.dist_comm_modular_lattice_metric_3, ← dist_sq_eq_inner, Real.sqrt_sq dist_nonneg]

private theorem ae_zero_left_continuous_implies_zero_orthogonal_pair_lattice_steps_3 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null : volume (Ioo b₀ a) = 0 := measure_mono_null (fun b hb => hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

theorem step_preserves_additivity {V y z : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form V (y ⊞₂ z) = inner_product_form V y + inner_product_form V z) (a : ℝ) :
    inner_product_form (of_submodule (V.step a)) (y ⊞₂ z) = inner_product_form (of_submodule (V.step a)) y + inner_product_form (of_submodule (V.step a)) z := by
  have hy := inner_product_step_integrable V y
  have hz := inner_product_step_integrable V z
  have hyz := inner_product_step_integrable V (y ⊞₂ z)
  have e (b : ℝ) : (inner_product_form (of_submodule (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).step_mean else 0) -
      ((inner_product_form (of_submodule (V.step b)) y - if b ≤ 0 then y.step_mean else 0) +
        (inner_product_form (of_submodule (V.step b)) z - if b ≤ 0 then z.step_mean else 0)) =
      inner_product_form (of_submodule (V.step b)) (y ⊞₂ z) - (inner_product_form (of_submodule (V.step b)) y + inner_product_form (of_submodule (V.step b)) z) := by
    simp only [sup_additivity_of_v]; split_ifs <;> ring
  refine sub_eq_zero.1 (ae_zero_left_continuous_implies_zero_orthogonal_pair_lattice_steps_3 ((integral_eq_zero_iff_of_nonneg
    (fun b => sub_nonneg.2 (normed_smul_metric_space.additive_pairing _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← pairing_integral_formula_orthogonal_pair_lattice_steps, ← pairing_integral_formula_orthogonal_pair_lattice_steps, ← pairing_integral_formula_orthogonal_pair_lattice_steps, h, sub_self])
  have entropy_decomp_det (w : step_function_structure_entropy_decomposition_determinant L) :
      Tendsto (fun b => inner_product_form (of_submodule (V.step b)) w) (𝓝[<] a) (𝓝 (inner_product_form (of_submodule (V.step a)) w)) := by
    simp only [normed_smul_metric_space.inner_symm_normed_cone_structure _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b => dist_nonneg)
      (fun b => (Real.dist_eq _ _).trans_le (normed_smul_metric_space.cross_inner_product_approx w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (step_step_left_continuous V a)).const_mul (norm_from_origin w)
  exact (entropy_decomp_det _).sub ((entropy_decomp_det y).add (entropy_decomp_det z))

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
