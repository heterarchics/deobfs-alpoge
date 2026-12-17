module

public import Proofs.coupling_step_functions
public import Proofs.step_indicator_integral_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

theorem integral_product_zero_on_quadrant {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (pair_snd_has_int_bound : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let part : (Ω → ℝ) → Measure (ℝ × ℝ) := fun u => (ν.withDensity fun ω => (u ω).toNNReal).map G
  have integral_preserved_under_construction_coupling_entropy_bounds : ∀ u, Measurable u → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      ∫ p, F p ∂part u = ∫ ω, max (u ω) 0 * F (G ω) ∂ν := fun u hu F hF => by
    rw [integral_map hG.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_smul hu.real_toNNReal]
    rfl
  have split : ∀ F : ℝ × ℝ → ℝ, Measurable F → Integrable (fun ω => f ω * F (G ω)) ν →
      ∫ ω, f ω * F (G ω) ∂ν = ∫ p, F p ∂part f - ∫ p, F p ∂part (-f) := fun F hF hi => by
    have dom : ∀ u : Ω → ℝ, Measurable u → (∀ ω, |u ω| = |f ω|) →
        Integrable (fun ω => max (u ω) 0 * F (G ω)) ν := fun u hu e =>
      hi.mono ((hu.max measurable_const).mul (hF.comp hG)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f ω), ← e]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _))
    rw [integral_preserved_under_construction_coupling_entropy_bounds f hf F hF, integral_preserved_under_construction_coupling_entropy_bounds (-f) hf.neg F hF,
      ← integral_sub (dom f hf fun _ => rfl) (dom (-f) hf.neg fun _ => abs_neg _)]
    simp only [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have fin : ∀ u, Integrable u ν → IsFiniteMeasure (part u) := fun u hu =>
    have : IsFiniteMeasure (ν.withDensity fun ω => (u ω).toNNReal) := isFiniteMeasure_withDensity_ofReal hu.2
    inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  have := fin f int
  have := fin (-f) int.neg
  have eq : part f = part (-f) := step_function_structure_entropy_decomposition_determinant.measure_eq_of_quadrant_eq fun a b => by
    have hs : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : ∀ ω, f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω) = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f ω := fun ω => by
      by_cases hω : G ω ∈ Ici a ×ˢ Ici b
      · rw [indicator_of_mem hω, indicator_of_mem (mem_preimage.2 hω), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt mem_preimage.1 hω), mul_zero]
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_one.indicator hs)
      (by simpa only [e] using int.indicator (hG hs))
    simp only [e] at this
    rw [integral_indicator (hG hs), h, integral_indicator_one hs, integral_indicator_one hs] at this
    linarith
  rw [split F hF pair_snd_has_int_bound, eq, sub_self]

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

private theorem ae_zero_left_limit_eq_zero {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! kernel_nonzero
  have := measure_mono_null (s := Ioo l a) (fun b hb => kernel_nonzero b hb) ae
  simp [hl.not_ge] at this

theorem step_preserves_zero_val {x y : step_function_structure_entropy_decomposition_determinant L} (hx : x.step_mean = 0) (h : ∀ a, 0 ≤ inner_product_def (is_unit_of_is_unit_submodule (y.step a)) x) (h0 : inner_product_def y x = 0)
    (a : ℝ) : inner_product_def (is_unit_of_is_unit_submodule (y.step a)) x = 0 := by
  have int := step_difference_integrable_orthogonal_pair_lattice_steps_2 y x
  rw [bilinear_form_integral_formula] at h0
  simp only [hx, ite_self, sub_zero] at int h0
  exact ae_zero_left_limit_eq_zero ((integral_eq_zero_iff_of_nonneg h int).1 h0)
    (((inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_left x)).tendsto _).comp (step_embedding_left_continuous_orthogonal_pair_lattice_steps_2 y a))

theorem scalar_mul_val_map (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (c • x).ad_equiv_t_scalar_action = x.ad_equiv_t_scalar_action.map fun t : ℝ => c * t :=
  unique_by_step _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, zero_step_eq_ite]
      split_ifs with h
      · rw [eq_univ_of_forall (s := _ ⁻¹' Ici a) fun t => by simpa using h, real_univ_eq_total, top_val]
      · rw [eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun t => by simpa using h, measureReal_empty, valued_complete_lattice.val_bot]
    · rw [smul_step_eq_step_div hc, ← real_icI_eq_val_step, preimage_const_mul_Ici₀ _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]

theorem product_measure_of_product_measure {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    joint_step_measure x y = x.ad_equiv_t_scalar_action.prod y.ad_equiv_t_scalar_action :=
  pair_measure_unique _ _ fun a b => by rw [measureReal_prod_prod, real_icI_eq_val_step, real_icI_eq_val_step, h]

def second_moment_above_threshold (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂joint_step_measure x y

theorem second_moment_nonneg (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : 0 ≤ second_moment_above_threshold x y a := integral_nonneg fun _ => sq_nonneg _

theorem inner_product_le_norm_sq (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : second_moment_above_threshold x y a ≤ hermitian_norm x ^ 2 := by
  rw [second_moment_eq_integral_sq, ← coupling_fst_map_eq x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (fst_memLp2_coupling x y).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

theorem inner_product_factorization {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : second_moment_above_threshold x y a = val (y.step a) * hermitian_norm x ^ 2 := by
  have := setIntegral_prod_mul (μ := x.ad_equiv_t_scalar_action) (ν := y.ad_equiv_t_scalar_action) (fun s : ℝ => s ^ 2) (fun _ : ℝ => (1 : ℝ)) univ (Ici a)
  simp only [mul_one, setIntegral_univ, setIntegral_const, smul_eq_mul] at this
  rw [second_moment_above_threshold, product_measure_of_product_measure h, this, real_icI_eq_val_step, second_moment_eq_integral_sq, mul_comm]

structure Flat (L : Type*) [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → step_function_structure_entropy_decomposition_determinant L → Prop
  image_measurable_set : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  up_n_eq_low_iff : ∀ {f g x y}, Rep f x → Rep g y → inner_product_def x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.ad_equiv_t_scalar_action = ν.map f

theorem pairwise_orthogonality.exists_bounded_finite_set {J : Type} [Fintype J] {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : pairwise_orthogonality x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν), ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, tag_of, iso, add, smul, coord, law, -⟩ := h.sorted_enumeration_exists
  have zero : tag_of 0 = 0 := by simpa using smul 0 0
  have inner_product_preserved_by_embedding : ∀ f g, inner_product_def (tag_of f) (tag_of g) = ∫ ω, f ω * g ω ∂ν := fun f g => by
    have : inner_product_def (tag_of f) (tag_of g) = inner ℝ g f := by
      rw [inner_product_def, hermitian_norm, hermitian_norm, ← zero, iso.dist_eq, iso.dist_eq, iso.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [this, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨ν, fin, ⟨fun f y => Measurable f ∧ ∃ F : Lp ℝ 2 ν, F =ᵐ[ν] f ∧ tag_of F = y, fun h => h.1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun j => ⟨measurable_pi_apply j, (coord j).imp fun F hF => ⟨hF.1, hF.2.1⟩⟩⟩
  · rintro f _ ⟨-, F, e, rfl⟩
    exact (Lp.memLp F).ae_eq e
  · exact fun hf h2 => ⟨_, hf, h2.toLp _, h2.coeFn_toLp, rfl⟩
  · rintro f g _ _ ⟨hf, F, e, rfl⟩ ⟨hg, G, e', rfl⟩
    exact ⟨hf.add hg, F + G, (Lp.coeFn_add F G).trans (e.add e'), add F G⟩
  · rintro c f _ ⟨hf, F, e, rfl⟩
    exact ⟨hf.const_mul _, (c : ℝ) • F, (Lp.coeFn_smul _ F).trans (e.const_smul (c : ℝ)), smul c F⟩
  · rintro f g _ _ ⟨-, F, e, rfl⟩ ⟨-, G, e', rfl⟩
    exact (inner_product_preserved_by_embedding F G).trans (integral_congr_ae (e.mul e'))
  · rintro f _ ⟨-, F, e, rfl⟩
    rw [law, Measure.map_congr e]

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
