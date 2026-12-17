module

public import Proofs.cell_decomposition_lp_embedding
public import Proofs.sign_function_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

theorem integral_vanishes_on_upper_level_sets {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (pair_snd_has_int_bound : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine step_function_structure_entropy_decomposition_determinant.Ici_determines_measure fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF pair_snd_has_int_bound, eq, sub_self]

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

private theorem ae_zero_left_limit_implies_zero_orthogonal_pair_lattice_steps_2 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra kernel_nonzero
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds kernel_nonzero))
  have h_ideal_membership_5 : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h_ideal_membership_5
  linarith [mem_Iio.1 hl]

theorem step_preserves_zero_measure {x y : step_function_structure_entropy_decomposition_determinant L} (hx : x.step_mean = 0)
    (h : ∀ a, 0 ≤ fin_sum_inclusion (lift_equiv (y.step a)) x) (h0 : fin_sum_inclusion y x = 0)
    (a : ℝ) : fin_sum_inclusion (lift_equiv (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => fin_sum_inclusion (lift_equiv (y.step b)) x
  have hg : (fun b => fin_sum_inclusion (lift_equiv (y.step b)) x - if b ≤ 0 then x.step_mean else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ inner_product_step_integrable y x
  have hint : ∫ b, g b = 0 := by rw [← h0, pairing_integral_formula_orthogonal_pair_lattice_steps y x, hg]
  refine ae_zero_left_limit_implies_zero_orthogonal_pair_lattice_steps_2 ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((continuous_inner_product_identities_2.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (step_step_left_continuous y a)

theorem scalar_mul_orthogonal_pair_lattice_steps (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (c • x).measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (marginal_measure_uniqueness (c • x) (μ := x.measure_m_equals_opaque_constant.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, zero_step_in_distinguished_subset]
    by_cases ha : a ≤ 0 <;> simp [ha, marginal_total_mass, lift_sum_formula, valued_complete_lattice.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, real_icI_eq_val_step, smul_step_eq_apply hc]

theorem pair_measure_prod {x y : step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    joint_step_measure x y = x.measure_m_equals_opaque_constant.prod y.measure_m_equals_opaque_constant := by
  refine (joint_measure_uniqueness x y (μ := x.measure_m_equals_opaque_constant.prod y.measure_m_equals_opaque_constant) fun a b => ?_)
  rw [measureReal_prod_prod, real_icI_eq_val_step, real_icI_eq_val_step, h]

def second_moment_above_threshold (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂joint_step_measure x y

theorem nonneg_orthogonal_pair_lattice_steps_3 (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : 0 ≤ second_moment_above_threshold x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem le_sq_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : second_moment_above_threshold x y a ≤ p_adic_norm_formula x ^ 2 := by
  rw [second_moment_as_integral, ← joint_measure_fst_marginal_eq x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (fst_memLp_two_product_measure x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

theorem eq_under_independence {x y : step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : second_moment_above_threshold x y a = val (y.step a) * p_adic_norm_formula x ^ 2 := by
  rw [second_moment_above_threshold, pair_measure_prod h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, real_icI_eq_val_step, second_moment_as_integral,
    smul_eq_mul]

structure Flat (L : Type*) [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → step_function_structure_entropy_decomposition_determinant L → Prop
  measurable_coe_x : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  invariant_2 : ∀ {f g x y}, Rep f x → Rep g y → fin_sum_inclusion x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.measure_m_equals_opaque_constant = ν.map f

theorem pairwise_orthogonality.existence_of_flat_representative {J : Type} [Fintype J] {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : pairwise_orthogonality x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, tag_of, iso, bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, hypothesis_name, analyticity_hyp_2, -⟩ := h.nonempty_lift_structure
  have existence_of_bounded_rel_index : tag_of 0 = 0 := by simpa using aeval_scaling_homogeneous_norm_and_integral_dependence 0 0
  have norm_from_origin_eq : ∀ F, p_adic_norm_formula (tag_of F) = ‖F‖ := fun F => by
    rw [normed_smul_metric_space.p_adic_norm_formula, ← existence_of_bounded_rel_index, iso.dist_eq, dist_zero_right]
  have embedding_preserves_inner_product : ∀ F G : Lp ℝ 2 ν, fin_sum_inclusion (tag_of F) (tag_of G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [normed_smul_metric_space.fin_sum_inclusion, norm_from_origin_eq, norm_from_origin_eq, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, tag_of (hf.toLp f) = z
      measurable_coe_x := fun hz => hz.1
      memLp := fun hz => hz.2.1
      ex := fun auxiliary_complex_matrix_G_result hf => ⟨_, auxiliary_complex_matrix_G_result, hf, rfl⟩
      add := ?_
      smul := ?_
      invariant_2 := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨auxiliary_complex_matrix_G_result, hf, rfl⟩ ⟨entropy_bound_m, hg, rfl⟩
    refine ⟨auxiliary_complex_matrix_G_result.add entropy_bound_m, hf.add hg, ?_⟩
    rw [← bound_add_diophantine_approximation_bounds_7, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨auxiliary_complex_matrix_G_result, hf, rfl⟩
    refine ⟨measurable_const.mul auxiliary_complex_matrix_G_result, hf.const_mul _, ?_⟩
    rw [← aeval_scaling_homogeneous_norm_and_integral_dependence, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [embedding_preserves_inner_product]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [analyticity_hyp_2]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := hypothesis_name j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
