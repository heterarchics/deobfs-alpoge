import Proofs.spectral_sl2_analytic_2
import Proofs.mollifier_product_measure

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem opaque_five_hypothesis_implication : derivative_identities_axioms → mollification_axioms → extension_operator_existence := by
  intro hD hA
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨κ, h1, h2, h3, h4, h5⟩ := valuation_integrality_spectral.bump_function n
    exact ⟨κ, ⟨isCompact_closedBall _ _, h1, h2⟩, h3, h4, h5⟩
  intro n V _ _ _ G κ hκ
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have unit_ball_embedding : Continuous κ := hκ.test.2.1.continuous
  have var_index_eq : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0 := hκ.test.2.2
  have ev : ∀ z, κ (-z) = κ z := fun z => by
    have h := hκ.primrec_mod_three (-1) z (by simp)
    rwa [neg_one_smul] at h
  obtain ⟨Φ, hΦ⟩ := valuation_integrality_spectral.exists_complex_to_real_linear_map_decomposition G.a G.b
  obtain ⟨ι, hι⟩ := valuation_integrality_spectral.complex_to_real_linear_map_restriction G.i
  obtain ⟨B, hB⟩ := valuation_integrality_spectral.complex_bilinear_to_real_bilinear G.q
  have hd : ∀ (f : E n → V) (y : E n), G.vec_val_eq_is_prop f y = Φ (fderiv ℝ f y) := fun f y => (hΦ (fderiv ℝ f y)).symm
  refine ⟨‖ι‖, fun ε hε K f hf => ?_⟩
  have hh : ∀ g : E n → V, Continuous g →
      G.hom κ ε g = fun y => ∫ p, (κ p.1 • -ι p.1) (g (y - p.2 • p.1)) ∂valuation_integrality_spectral.nonunit_iff_has_zero n ε := by
    intro g hg
    funext y
    rw [← valuation_integrality_spectral.integral_negation_swap unit_ball_embedding var_index_eq hε.le ι hg y]
    simp only [clifford_module_structure.hom, hι]
  have hfc : Continuous f := hf.2.1.continuous
  have m1 : Measurable fun z : E n => ε • z := (continuous_const_smul ε).measurable
  have rho_inv_mul_eq_one : Measurable fun p : E n × ℝ => p.2 • p.1 := (continuous_snd.smul continuous_fst).measurable
  have A1 := hA n V V (E n) volume (fun z => ε • z) K f m1 hf
  have A2 := hA n V V (E n × ℝ) (valuation_integrality_spectral.nonunit_iff_has_zero n ε) (fun p => p.2 • p.1) K f rho_inv_mul_eq_one hf
  have ci : Continuous fun p : E n × ℝ => -ι p.1 := (ι.continuous.comp continuous_fst).neg
  obtain ⟨t1, d1⟩ := A1.2 (fun z => κ z • ContinuousLinearMap.id ℝ V) ε
    (valuation_integrality_spectral.integrable_kappa_smul_continuous unit_ball_embedding var_index_eq (g := fun _ => ContinuousLinearMap.id ℝ V) continuous_const)
    (Eventually.of_forall fun z h => valuation_integrality_spectral.norm_bound_on_support_mollifier_product_measure var_index_eq hε.le le_rfl h)
  obtain ⟨t2, d2⟩ := A2.2 (fun p => κ p.1 • -ι p.1) ε (valuation_integrality_spectral.integrable_kappa_smul_on_product_measure unit_ball_embedding var_index_eq ε ci) (valuation_integrality_spectral.norm_bound_on_support var_index_eq ε fun p => -ι p.1)
  have nz_witness : compact_support_smooth (cthickening ε K) (mollified_function_spectral_sl2_analytic κ ε f) := t1
  have valuation_ring_result_2 : ∀ y X, fderiv ℝ (mollified_function_spectral_sl2_analytic κ ε f) y X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X := d1
  have specialized_dimension : compact_support_smooth K (G.vec_val_eq_is_prop f) := by
    refine ⟨hf.1, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
    · have h := hD n V G f y hf.2.1.contDiffAt
      exact h.1.add h.2.1
    · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hf.1.isClosed.isOpen_compl.mem_nhds hy] with w hw using hf.2.2 w hw
      rw [hd, h.fderiv_eq]
      simp
  have eval_shift_hom : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X := by
    intro w X
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hD n V G f w hf.2.1.contDiffAt
    have h1 : (fun z => G.i X (f z)) = ι X ∘ f := funext fun z => (hι X (f z)).symm
    have h2 := ((ι X).hasFDerivAt.comp w (hf.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    have h3 := h X
    rw [hd, hd, h1, h2, ← hι] at h3
    exact h3
  refine ⟨nz_witness, by rw [hh f hfc]; exact t2, ?_, ?_, specialized_dimension, ?_, ?_, fun K' f' c hf' => ⟨?_, ?_, ?_⟩⟩
  · have integrable_fderiv_smul : Integrable κ := unit_ball_embedding.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) var_index_eq)
    have h := A1.1 κ (mollified_function_spectral_sl2_analytic κ ε f) integrable_fderiv_smul hκ.nonneg nz_witness.2.1.continuous
      fun y => valuation_integrality_spectral.norm_integral_mollifier_bound hκ.nonneg fun z => f (y - ε • z)
    rwa [hκ.mass, one_mul] at h
  · have h := A2.1 (fun p => κ p.1 • ‖ι‖) _ (valuation_integrality_spectral.integrable_kappa_smul_on_product_measure unit_ball_embedding var_index_eq ε (g := fun _ => ‖ι‖) continuous_const)
      (fun p => mul_nonneg (hκ.nonneg p.1) (norm_nonneg ι)) t2.2.1.continuous
      fun y => valuation_integrality_spectral.norm_integral_mollified_shifted_bound unit_ball_embedding var_index_eq hκ.nonneg ε ι hfc y
    rw [valuation_integrality_spectral.integral_mollifier_constant unit_ball_embedding var_index_eq hκ.mass hε.le] at h
    rw [hh f hfc]
    exact h
  · funext y
    rw [hd, valuation_integrality_spectral.over_commute unit_ball_embedding var_index_eq ε Φ hf.2.1 y (valuation_ring_result_2 y)]
    simp only [mollified_function_spectral_sl2_analytic, hd]
  · funext y
    rw [hh f hfc, hh _ specialized_dimension.2.1.continuous, Pi.add_apply, Pi.sub_apply]
    simp only [hd]
    exact valuation_integrality_spectral.mollified_difference_identity unit_ball_embedding var_index_eq hκ.mass hε.le ι Φ hf.2.1 eval_shift_hom y (d2 y)
  · have continuous_f' : Continuous f' := hf'.2.1.continuous
    funext y
    have choice_I2_lower_bound := valuation_integrality_spectral.integrable_kappa_smul_continuous unit_ball_embedding var_index_eq (g := fun z => c • f (y - ε • z)) (by fun_prop)
    have choice_alpha_exponential_bound := valuation_integrality_spectral.integrable_kappa_smul_continuous unit_ball_embedding var_index_eq (g := fun z => f' (y - ε • z)) (by fun_prop)
    simp only [mollified_function_spectral_sl2_analytic, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [integral_add choice_I2_lower_bound choice_alpha_exponential_bound, ← integral_smul]
    simp only [smul_comm c (κ _)]
  · have continuous_f' : Continuous f' := hf'.2.1.continuous
    have hc : Continuous (c • f) := hfc.const_smul c
    rw [hh _ (hc.add continuous_f'), hh f hfc, hh f' continuous_f']
    funext y
    have choice_I2_lower_bound := valuation_integrality_spectral.integrable_mollified_shifted_derivative unit_ball_embedding var_index_eq ε ι hc y
    have choice_alpha_exponential_bound := valuation_integrality_spectral.integrable_mollified_shifted_derivative unit_ball_embedding var_index_eq ε ι continuous_f' y
    have e : ∀ (p : E n × ℝ) (v : V), (κ p.1 • -ι p.1) (c • v) = c • (κ p.1 • -ι p.1) v := by
      intro p v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hι, map_smul, smul_neg,
        smul_comm c (κ _)]
    simp only [Pi.add_apply, map_add]
    rw [integral_add choice_I2_lower_bound choice_alpha_exponential_bound]
    simp only [Pi.smul_apply, e, integral_smul]
  · simp only [mollified_function_spectral_sl2_analytic, ← hB]
    exact valuation_integrality_spectral.symmetric_mollifier_bilinear_swap unit_ball_embedding var_index_eq ev ε B hf.1 hf'.1 hfc hf'.2.1.continuous hf.2.2 hf'.2.2

end ideal_saturation_main_theorems.spectral_sl2_analytic
