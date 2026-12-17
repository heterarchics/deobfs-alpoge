import Proofs.order_weight_cocycle_props
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order

private theorem covering_map_path_lift {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {π : Z → X} {Ω : Set X} (hπ : IsCoveringMapOn π Ω) {x : ℝ → X} {l : ℝ} (hl : 0 < l)
    (hx : ContinuousOn x (Icc 0 l)) (h_sub_eq : ∀ θ ∈ Icc 0 l, x θ ∈ Ω) (z₀ : Z) (hz₀ : π z₀ = x 0) :
    ∃ γ : ℝ → Z, Continuous γ ∧ ∀ θ ∈ Icc 0 l, π (γ θ) = x θ := by
  have hmem : ∀ t : unitInterval, l * (t : ℝ) ∈ Icc 0 l := fun t =>
    ⟨mul_nonneg hl.le t.2.1, mul_le_of_le_one_right hl.le t.2.2⟩
  let γ₁ : C(unitInterval, Ω) :=
    ⟨fun t => ⟨x (l * t), h_sub_eq _ (hmem t)⟩,
      ((hx.comp_continuous (continuous_const.mul continuous_subtype_val) hmem).subtype_mk _)⟩
  have hz : π z₀ ∈ Ω := hz₀ ▸ h_sub_eq 0 ⟨le_rfl, hl.le⟩
  obtain ⟨Γ, hΓ, -⟩ := hπ.isCoveringMap_restrictPreimage.exists_path_lifts γ₁ ⟨z₀, hz⟩
    (Subtype.ext (by simp [γ₁, hz₀]))
  refine ⟨fun θ => (Γ (projIcc 0 1 zero_le_one (θ / l))).1, continuous_subtype_val.comp
    (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const l))), ?_⟩
  intro θ hθ
  have h2 : θ / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hl.le, (div_le_one hl).2 hθ.2⟩
  have h1 := congrArg Subtype.val (congrFun hΓ (projIcc 0 1 zero_le_one (θ / l)))
  simp only [Function.comp_apply, Set.restrictPreimage, γ₁, ContinuousMap.coe_mk,
    projIcc_of_mem _ h2, MapsTo.val_restrict_apply] at h1
  show π (Γ (projIcc 0 1 zero_le_one (θ / l))).1 = x θ
  rw [projIcc_of_mem _ h2, h1, mul_div_cancel₀ θ hl.ne']

theorem order_prop_13_instance : order_prop_13_order_weight_and_properties := by
  intro _ h_extra_63 htrace X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη hxC hxl hm
  obtain ⟨ha, hμ, -⟩ := htrace X Z G T C π c w μ a u hC hπ hconn
  obtain ⟨-, -, -, obtained_result, obtain_last_component⟩ := h_extra_63 X Z G C π hC hπ
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.le⟩
  have hlm : l ∈ Icc 0 l := ⟨hl.le, le_rfl⟩
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (hxC 0 h0).1
  obtain ⟨γ, hγ, hγx⟩ :=
    covering_map_path_lift hπ.covering hl hx (fun θ hθ => (hxC θ hθ).1) z₀ hz₀
  have h_diag_bound : π (γ 0) ∈ C.Ω := (hγx 0 h0).symm ▸ (hxC 0 h0).1
  obtain ⟨g, hg, -⟩ := hπ.trans (γ 0) (γ l) h_diag_bound (by rw [hγx l hlm, hγx 0 h0, hxl])
  obtain ⟨b, hb⟩ := hm γ hγ.continuousOn hγx g hg.symm
  set h : ℝ → ℝ := fun θ => u (γ θ) b with hh
  have multi_index_state_construction : h l - h 0 = -m := by
    have h_cond : π (g • γ 0) ∈ C.Ω := (hπ.inv g (γ 0)).symm ▸ h_diag_bound
    have e1 := hconn.shift (g • γ 0) b (g • b) m h_cond hb
    have e2 := hconn.inv g (γ 0) b h_diag_bound
    simp only [hh, ← hg]
    linarith
  have hloc : ∀ lattice_height_bound_2 ∈ Icc 0 l, ∃ φ : ℂ → ℝ, (∀ᶠ θ in 𝓝[Icc 0 l] lattice_height_bound_2, h θ = φ (η θ)) ∧
      DifferentiableAt ℝ φ (η lattice_height_bound_2) ∧ ‖a (x lattice_height_bound_2) + fderiv ℝ φ (η lattice_height_bound_2)‖ ^ 2 ≤ μ (x lattice_height_bound_2) := by
    intro lattice_height_bound_2 hθ₀
    have hz : π (γ lattice_height_bound_2) ∈ C.Ω := (hγx lattice_height_bound_2 hθ₀).symm ▸ (hxC lattice_height_bound_2 hθ₀).1
    have hp : ∀ θ ∈ Icc 0 l, C.p (π (γ θ)) 0 = η θ := fun θ hθ => by
      rw [hγx θ hθ]; exact (hxC θ hθ).2
    obtain ⟨O, τ, hτ, hO, h_nonvanish_2⟩ := obtained_result (γ lattice_height_bound_2) hz
    rw [hp lattice_height_bound_2 hθ₀] at hO h_nonvanish_2
    have homogeneous_form_eval_diophantine_approximation_main_2 := ((obtain_last_component O τ hτ).2.1 (η lattice_height_bound_2) hO).1
    rw [h_nonvanish_2] at homogeneous_form_eval_diophantine_approximation_main_2
    have ht : Tendsto γ (𝓝[Icc 0 l] lattice_height_bound_2) (𝓝[π ⁻¹' C.Ω] (γ lattice_height_bound_2)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun θ hθ => show π (γ θ) ∈ C.Ω from
          (hγx θ hθ).symm ▸ (hxC θ hθ).1⟩
    obtain ⟨-, -, hu1, hbound⟩ := hconn.leaf O τ hτ
    refine ⟨fun t => u (τ t) b, ?_, ((hu1 b).differentiableOn one_ne_zero (η lattice_height_bound_2) hO).differentiableAt
      (hτ.1.mem_nhds hO), ?_⟩
    · filter_upwards [ht.eventually homogeneous_form_eval_diophantine_approximation_main_2, self_mem_nhdsWithin] with θ e hθ
      rw [hp θ hθ] at e
      simp only [hh, e]
    · have := (hbound (η lattice_height_bound_2) hO).2.2 b
      rwa [h_nonvanish_2, hγx lattice_height_bound_2 hθ₀] at this
  have eta_le_one_2 : Differentiable ℝ η := hη.differentiable one_ne_zero
  have eta_bound : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have h_card_icc : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have hcont : ContinuousOn h (Icc 0 l) := fun lattice_height_bound_2 hθ₀ => by
    obtain ⟨φ, homogeneous_form_eval_diophantine_approximation_main_2, hφ, -⟩ := hloc lattice_height_bound_2 hθ₀
    exact (hφ.continuousAt.comp eta_le_one_2.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq
      homogeneous_form_eval_diophantine_approximation_main_2 (homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhdsWithin hθ₀)
  have hderiv : ∀ lattice_height_bound_2 ∈ Ioo 0 l, HasDerivAt h (deriv h lattice_height_bound_2) lattice_height_bound_2 ∧
      |a (x lattice_height_bound_2) (deriv η lattice_height_bound_2) + deriv h lattice_height_bound_2| ≤ √(μ (x lattice_height_bound_2)) * ‖deriv η lattice_height_bound_2‖ := by
    intro lattice_height_bound_2 hθ₀
    obtain ⟨φ, homogeneous_form_eval_diophantine_approximation_main_2, hφ, hb⟩ := hloc lattice_height_bound_2 (Ioo_subset_Icc_self hθ₀)
    have eval_diophantine_fn : h =ᶠ[𝓝 lattice_height_bound_2] φ ∘ η := by
      rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hθ₀.1 hθ₀.2)] at homogeneous_form_eval_diophantine_approximation_main_2
    have hd : HasDerivAt h (fderiv ℝ φ (η lattice_height_bound_2) (deriv η lattice_height_bound_2)) lattice_height_bound_2 :=
      (hφ.hasFDerivAt.comp_hasDerivAt lattice_height_bound_2 (eta_le_one_2 lattice_height_bound_2).hasDerivAt).congr_of_eventuallyEq eval_diophantine_fn
    rw [hd.deriv]
    refine ⟨hd, ?_⟩
    have hn : ‖a (x lattice_height_bound_2) + fderiv ℝ φ (η lattice_height_bound_2)‖ ≤ √(μ (x lattice_height_bound_2)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hb
    calc |a (x lattice_height_bound_2) (deriv η lattice_height_bound_2) + fderiv ℝ φ (η lattice_height_bound_2) (deriv η lattice_height_bound_2)|
        = ‖(a (x lattice_height_bound_2) + fderiv ℝ φ (η lattice_height_bound_2)) (deriv η lattice_height_bound_2)‖ := by
          rw [Real.norm_eq_abs, add_apply]
      _ ≤ ‖a (x lattice_height_bound_2) + fderiv ℝ φ (η lattice_height_bound_2)‖ * ‖deriv η lattice_height_bound_2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ √(μ (x lattice_height_bound_2)) * ‖deriv η lattice_height_bound_2‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hmaps : MapsTo x (Icc 0 l) C.Ω := fun θ hθ => (hxC θ hθ).1
  have h_chart_def : ContinuousOn (fun θ => a (x θ) (deriv η θ)) (Icc 0 l) :=
    (ha.comp hx hmaps).clm_apply eta_bound.continuousOn
  have hBc : ContinuousOn (fun θ => √(μ (x θ)) * ‖deriv η θ‖) (Icc 0 l) :=
    (hμ.comp hx hmaps).sqrt.mul (continuous_norm.comp eta_bound).continuousOn
  have hA : IntervalIntegrable (fun θ => a (x θ) (deriv η θ)) volume 0 l :=
    (h_card_icc ▸ h_chart_def).intervalIntegrable
  have hB : IntervalIntegrable (fun θ => √(μ (x θ)) * ‖deriv η θ‖) volume 0 l :=
    (h_card_icc ▸ hBc).intervalIntegrable
  obtain ⟨canonical_measure_existence_and_properties, h_in_z_a⟩ := isCompact_Icc.exists_bound_of_continuousOn h_chart_def
  obtain ⟨power_series_valuation_galois, ps_val_galois⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hD : IntervalIntegrable (deriv h) volume 0 l := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2
      (IntegrableOn.of_bound measure_Ioo_lt_top (stronglyMeasurable_deriv h).aestronglyMeasurable
        (power_series_valuation_galois + canonical_measure_existence_and_properties) (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_))
    have e1 := (hderiv θ hθ).2
    have e2 := h_in_z_a θ (Ioo_subset_Icc_self hθ)
    have eval_one_neg_three_sum_twelve := ps_val_galois θ (Ioo_subset_Icc_self hθ)
    rw [Real.norm_eq_abs] at e2 eval_one_neg_three_sum_twelve ⊢
    have eval_one_plus_three_sum_twelve := le_abs_self (√(μ (x θ)) * ‖deriv η θ‖)
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have h_locally_finite_type_16 : ∫ θ in (0 : ℝ)..l, deriv h θ = h l - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hcont
      (fun θ hθ => (hderiv θ hθ).1) hD
  have hsum : (∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m =
      ∫ θ in (0 : ℝ)..l, (a (x θ) (deriv η θ) + deriv h θ) := by
    rw [intervalIntegral.integral_add hA hD, h_locally_finite_type_16, multi_index_state_construction, sub_eq_add_neg]
  rw [hsum]
  refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans ?_
  exact intervalIntegral.integral_mono_on_of_le_Ioo hl.le (hA.add hD).abs hB
    fun θ hθ => (hderiv θ hθ).2

end bounded_height_framework.height_bound_conjectures_2.Order
