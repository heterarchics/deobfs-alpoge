module

public import Proofs.joint_measure_shifts
public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

private def step_indicator_diff_orthogonal_pair_lattice_steps (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem eq_G_minus (s : ℝ) :
    (step_indicator_diff_orthogonal_pair_lattice_steps s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |step_indicator_diff_orthogonal_pair_lattice_steps s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a => ?_, fun a => ?_⟩ <;>
    simp only [step_indicator_diff_orthogonal_pair_lattice_steps, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem indicator_inv_integrable (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem integral_interval_indicator (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_sign_function (s : ℝ) : Integrable (step_indicator_diff_orthogonal_pair_lattice_steps s) := by
  rw [(eq_G_minus s).1]; exact (indicator_inv_integrable _ _).sub (indicator_inv_integrable _ _)

private theorem integral_eq_s (s : ℝ) : ∫ a, step_indicator_diff_orthogonal_pair_lattice_steps s a = s := by
  rw [(eq_G_minus s).1, integral_sub (indicator_inv_integrable _ _) (indicator_inv_integrable _ _), integral_interval_indicator,
    integral_interval_indicator, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_eq_abs_s (s : ℝ) : ∫ a, |step_indicator_diff_orthogonal_pair_lattice_steps s a| = |s| := by
  simp only [(eq_G_minus s).2]
  rw [integral_add (indicator_inv_integrable _ _) (indicator_inv_integrable _ _), integral_interval_indicator, integral_interval_indicator, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem entropy_integrability (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => step_indicator_diff_orthogonal_pair_lattice_steps q.1.1 q.2 * q.1.2) ((joint_step_measure x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => step_indicator_diff_orthogonal_pair_lattice_steps q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (integrable_sign_function p.1).mul_const p.2, ?_⟩
  refine (product_coords_integrable x y).abs.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integral_abs_eq_abs_s, abs_mul]

private theorem inner_product_integral_step_formula (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    inner_product_form (of_submodule (x.step a)) y - (if a ≤ 0 then y.step_mean else 0) = ∫ p, step_indicator_diff_orthogonal_pair_lattice_steps p.1 a * p.2 ∂joint_step_measure x y := by
  have h1 : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (joint_step_measure x y) := by
    refine ((pair_snd_integrable x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => if a ≤ 0 then p.2 else 0) (joint_step_measure x y) := by
    split_ifs
    exacts [pair_snd_integrable x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      step_indicator_diff_orthogonal_pair_lattice_steps p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold step_indicator_diff_orthogonal_pair_lattice_steps; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, pairing_step_integral_formula, y_mean_via_measure x y]
  split_ifs <;> simp

theorem inner_product_step_integrable (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable fun a => inner_product_form (of_submodule (x.step a)) y - if a ≤ 0 then y.step_mean else 0 :=
  (entropy_integrability x y).integral_prod_right.congr (ae_of_all _ fun a => (inner_product_integral_step_formula x y a).symm)

theorem pairing_integral_formula_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form x y = ∫ a, (inner_product_form (of_submodule (x.step a)) y - if a ≤ 0 then y.step_mean else 0) := by
  calc inner_product_form x y = ∫ p, p.1 * p.2 ∂joint_step_measure x y := invariant_x x y
    _ = ∫ p, (∫ a, step_indicator_diff_orthogonal_pair_lattice_steps p.1 a * p.2) ∂joint_step_measure x y := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [integral_mul_const, integral_eq_s]
    _ = ∫ a, ∫ p, step_indicator_diff_orthogonal_pair_lattice_steps p.1 a * p.2 ∂joint_step_measure x y := integral_integral_swap (entropy_integrability x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a => (inner_product_integral_step_formula x y a).symm)

theorem lattice_meet_integrable (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [pairing_of_L_eq_inf_val, step_mean_eq_val, inf_comm] using inner_product_step_integrable x (of_submodule S)

theorem inner_product_step_of_set (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form (of_submodule S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [inner_symm_normed_cone_structure, pairing_integral_formula_orthogonal_pair_lattice_steps]
  simp only [pairing_of_L_eq_inf_val, step_mean_eq_val, inf_comm]

theorem dist_sq_eq_inner (S T : L) : dist (of_submodule S) (of_submodule T) ^ 2 = valued_lattice.D1_lt_d S T := by
  have h := pairing_of_L_eq_inf_val S T
  simp only [normed_smul_metric_space.inner_product_form] at h
  rw [valued_lattice.formula_modular_lattice_metric]
  linarith [step_second_moment_eq_val S, step_second_moment_eq_val T]

private theorem step_val_dense_below (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {u : ℝ} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := valued_lattice.down (fun n : ℕ => x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h => x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact val_nonneg_orthogonal_pair_lattice_steps_3 _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((val_monotone_orthogonal_pair_lattice_steps_3 hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem step_val_left_continuous_dual_step_coupling_integrals (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu => eventually_nhdsWithin_of_forall fun b hb =>
    hu.trans_le (val_monotone_orthogonal_pair_lattice_steps_3 (x.anti (le_of_lt hb))), fun u hu => ?_⟩
  obtain ⟨b, hb, hbu⟩ := step_val_dense_below x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (val_monotone_orthogonal_pair_lattice_steps_3 (x.anti hc.1.le)).trans_lt hbu

theorem step_step_left_continuous (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => of_submodule (x.step b)) (𝓝[<] a) (𝓝 (of_submodule (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((step_val_left_continuous_dual_step_coupling_integrals x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
  have hle : x.step a ≤ x.step b := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := of_submodule (x.step b))), dist_sq_eq_inner, valued_lattice.D1_lt_d,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem inner_product_step_left_continuous (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => inner_product_form (of_submodule (x.step b)) y) (𝓝[<] a) (𝓝 (inner_product_form (of_submodule (x.step a)) y)) := by
  have h := step_step_left_continuous x a
  simp only [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.norm_from_origin]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem val_meet_step_left_continuous (S : L) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [pairing_of_L_eq_inf_val, inf_comm] using inner_product_step_left_continuous x (of_submodule S) a

theorem tendsto_le_of_ae_le_left {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, h_mu_bound_2⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds h_mu_bound_2)))
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

theorem ae_eq_of_left_continuous {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (tendsto_le_of_ae_le_left (ae.mono fun _ h _ => h.le) hf hg)
    (tendsto_le_of_ae_le_left (ae.mono fun _ h _ => h.ge) hg hf)

theorem integrable_ae_eq_of_integral_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem eq_integral {deg : L → ℝ} {x : step_function_structure_entropy_decomposition_determinant L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    degree_integral_orthogonal_pair_lattice_steps deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [degree_integral_orthogonal_pair_lattice_steps, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem eval_top_equals_norm (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (of_submodule ⊤) x = x.step_mean := by
  rw [step_top_eq_const_one, pairing_const_left, one_mul]

theorem eval_as_sup_over_principal_ideals (z x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form z x = degree_integral_orthogonal_pair_lattice_steps (fun S => inner_product_form (of_submodule S) x) z := by
  have h := eq_integral (deg := fun S => inner_product_form (of_submodule S) x) (x := z)
    (by simpa only [eval_top_equals_norm] using inner_product_step_integrable z x)
  simp only [eval_top_equals_norm] at h
  rw [h, pairing_integral_formula_orthogonal_pair_lattice_steps]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
