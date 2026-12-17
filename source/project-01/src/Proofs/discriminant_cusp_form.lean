import Mathlib
import Proofs.analytic_germ_valuation
import Proofs.eisenstein_series_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.J.cusp_form_discriminant_decay

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem e4_differentiable_on_upper_half_plane : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) upper_half_plane_abc_analytic_foundation :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem discriminant_differentiable_on_upper_half_plane : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) upper_half_plane_abc_analytic_foundation :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem delta_differentiable_on_upper_half_plane : DifferentiableOn ℂ upper_half_part upper_half_plane_abc_analytic_foundation :=
  (e4_differentiable_on_upper_half_plane.pow 3).div discriminant_differentiable_on_upper_half_plane (fun _ _ => discriminant_ne_zero _)

theorem discriminant_sl2_transformation_cusp_form_discriminant_decay (γ : SL(2, ℤ)) (τ : ℍ) : j_invariant_abc_analytic_foundation (γ • τ) = j_invariant_abc_analytic_foundation τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have kernel_nonzero : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold j_invariant_abc_analytic_foundation
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem epsilon_dominance_contradiction (residual_vector : ℝ) (hy0 : 0 < residual_vector) : ∃ C : ℝ, ∀ τ : ℍ, residual_vector ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with h_theta_zero_linear
  have h_exists_f_2 : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * residual_vector) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * residual_vector < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨h_exists_f_2.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hq_def
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [hq_def, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have group_action_jet_smoothness : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, group_action_jet_smoothness, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem P_equals_G_nonzero_q (q : ℂ) (hq : q ≠ 0) : abc_analytic_foundation.P.limit_of_frobenius_twists q = G q := by
  simp only [abc_analytic_foundation.P.limit_of_frobenius_twists, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem cusp_E4_at_zero_equals_one : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.E4_tends_to_one_at_infinity.limUnder_eq

theorem G_analytic_at_zero : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [cusp_E4_at_zero_equals_one]; norm_num)

theorem germ_at_zero : G 0 = 0 := by
  simp only [G, cusp_E4_at_zero_equals_one, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem agg_zero_eq_zero : abc_analytic_foundation.P.limit_of_frobenius_twists 0 = 0 := by
  have h1 : abc_analytic_foundation.P.limit_of_frobenius_twists 0 = limUnder (𝓝[≠] (0 : ℂ)) abc_analytic_foundation.P.limit_of_frobenius_twists :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := G_analytic_at_zero.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [germ_at_zero] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (P_equals_G_nonzero_q q hq).symm)

theorem P_equals_G_everywhere : abc_analytic_foundation.P.limit_of_frobenius_twists = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, agg_zero_eq_zero, germ_at_zero]
  · exact P_equals_G_nonzero_q q hq

theorem P_analytic_at_zero : AnalyticAt ℂ abc_analytic_foundation.P.limit_of_frobenius_twists 0 := by
  rw [P_equals_G_everywhere]
  exact G_analytic_at_zero

end

end abc_analytic_foundation.J.cusp_form_discriminant_decay

namespace abc_analytic_foundation.J.cusp_form_discriminant_decay

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem E4_norm_lower_bound_cusp_form_discriminant_decay : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.E4_tends_to_one_at_infinity.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem computable_list_tail : ∃ covering_property_fast_growing_bounds_algebraic C : ℝ, ∀ z : ℂ, covering_property_fast_growing_bounds_algebraic ≤ z.im →
    upper_half_part z * abc_analytic_foundation.P.limit_of_frobenius_twists (e_anticommutation z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖upper_half_part z‖ := by
  obtain ⟨A, hA⟩ := E4_norm_lower_bound_cusp_form_discriminant_decay
  obtain ⟨C1, spectrum_map_comp_4⟩ := epsilon_dominance_contradiction 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have coordinate_satisfies_H : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have h_im_eq : τ.im = z.im := rfl
  have upper_half_eq : upper_half_part z = j_invariant_abc_analytic_foundation τ := by
    unfold upper_half_part
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have h_e4_nonzero : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : e_anticommutation z = Function.Periodic.qParam 1 (τ : ℂ) := abc_analytic_foundation.q_param_equals_periodic_qparam z
  have hh : abc_analytic_foundation.P.limit_of_frobenius_twists (e_anticommutation z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, P_equals_G_nonzero_q _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [upper_half_eq, hh]
    unfold j_invariant_abc_analytic_foundation
    field_simp
  · rw [upper_half_eq]
    have hD := spectrum_map_comp_4 τ (by rw [h_im_eq]; exact coordinate_satisfies_H)
    rw [h_im_eq] at hD
    have discriminant_pos : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have exp_nilpotent_intertiner := Real.exp_pos (-2 * Real.pi * z.im)
    have h_c1_pos : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have lie_adj_intertwining : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖j_invariant_abc_analytic_foundation τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold j_invariant_abc_analytic_foundation
      rw [norm_div, norm_pow]
    have h_exp_pos := Real.exp_pos (2 * Real.pi * z.im)
    have v_le_bound_expr : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖j_invariant_abc_analytic_foundation τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) discriminant_pos]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD h_exp_pos.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have nonvanishing_log_representation := Real.log_le_log (by positivity) v_le_bound_expr
    rw [Real.log_div h_exp_pos.ne' (by positivity), Real.log_exp] at nonvanishing_log_representation
    linarith

theorem j_cusp_form_discriminant_decay : abc_analytic_foundation.P.s_unit_equation_bound := by
  intro c
  obtain ⟨τ, hτ⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.e4_cubed_discriminant_multiple_theorem c
  refine ⟨τ, ?_⟩
  unfold j_invariant_abc_analytic_foundation
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end abc_analytic_foundation.J.cusp_form_discriminant_decay

namespace abc_analytic_foundation.J

theorem bad_event_condition_holds : abc_analytic_foundation.P.galois_sum_bound :=
  ⟨⟨cusp_form_discriminant_decay.delta_differentiable_on_upper_half_plane, cusp_form_discriminant_decay.discriminant_differentiable_on_upper_half_plane⟩, cusp_form_discriminant_decay.discriminant_sl2_transformation_cusp_form_discriminant_decay, cusp_form_discriminant_decay.epsilon_dominance_contradiction,
    cusp_form_discriminant_decay.P_analytic_at_zero, cusp_form_discriminant_decay.agg_zero_eq_zero, cusp_form_discriminant_decay.computable_list_tail⟩

theorem j_hecke_relation_j_invariant_3 : abc_analytic_foundation.P.s_unit_equation_bound := cusp_form_discriminant_decay.j_cusp_form_discriminant_decay

end abc_analytic_foundation.J
