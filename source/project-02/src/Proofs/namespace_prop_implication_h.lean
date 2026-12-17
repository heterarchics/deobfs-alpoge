import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace nested_prop_implication_h

open MeasureTheory Filter main_multivariable_approximation

theorem inner_namespace_prop_implication_h : prop_implication_h_main_implication_framework := by
  intro extended_scheme_structure_instance matrix_product_identity_implication ap ws m_theorem n Y _ _ C φ F s v hC hpc hφ hs hs0 frame_derivative_formula hF h_f
  have hG : C.manifold_structure := extended_scheme_structure_instance.germ n Y C hC
  have hM : C.measure_structure_fiber_bundle_lifts_and_structures := extended_scheme_structure_instance.mass n Y C hC
  have h_map_sum : C.differential_operator_structure := extended_scheme_structure_instance.form n Y C hC
  have theorem_aux : ∀ y ∈ C.base, ContDiffAt ℝ 2 s y := fun y hy =>
    (hs.contDiffAt (hC.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_tendsto_8 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 3 - s z - Real.exp (s z)) C.base :=
    (contDiffOn_const.sub hs).sub hs.exp
  have h_chart_def : ContinuousOn (fun z => 4 * Real.exp (-s z)) C.base :=
    continuousOn_const.mul hs.continuousOn.neg.rexp
  have hpos : ∀ y ∈ C.base, 0 < 3 - s y - Real.exp (s y) ∧ 0 < 4 * Real.exp (-s y) := by
    intro y hy
    have h1 := hs0 y hy
    have h2 : Real.exp (s y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    exact ⟨by linarith, by positivity⟩
  have h_nilpotent_3 : ∀ x ∈ C.image_subring, 0 ≤ F x ∧ ∀ a,
      0 ≤ (3 - s (C.p x) - Real.exp (s (C.p x))) * C.tag_of φ x a
        - complex_hessian_quadratic_form_main_multivariable_approximation (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖real_function_inner_product (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2 / (4 * Real.exp (-s (C.p x))) ∧
      ‖prod_mk_2 (v x) a‖ ^ 2 ≤ F x * ((3 - s (C.p x) - Real.exp (s (C.p x))) * C.tag_of φ x a
        - complex_hessian_quadratic_form_main_multivariable_approximation (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖real_function_inner_product (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2
          / (4 * Real.exp (-s (C.p x)))) := by
    intro x hx
    obtain ⟨hF0, hFa⟩ := h_f x hx
    refine ⟨hF0, fun a => ?_⟩
    obtain ⟨h0, hle⟩ := hFa a
    have key := (matrix_product_identity_implication n s (C.p x) a (C.tag_of φ x a) (theorem_aux _ hx) (hs0 _ hx)).2 (hφ.2 x hx a) h0
    exact ⟨h0.trans key, hle.trans (mul_le_mul_of_nonneg_left key hF0)⟩
  have ap_specialized := ap n Y C φ F (fun z => 3 - s z - Real.exp (s z)) (fun z => 4 * Real.exp (-s z)) v
    hC hpc hφ h_tendsto_8 h_chart_def hpos frame_derivative_formula hF h_nilpotent_3
  have hφc : ContinuousOn φ C.image_subring := (hG.smooth ℝ φ hφ.1).1
  have p_prime_complex_def : ContinuousOn (fun x => s (C.p x)) C.image_subring :=
    hs.continuousOn.comp hC.cont.continuousOn (fun x hx => hx)
  have hwc : ContinuousOn (fun x => ((3 - s (C.p x) - Real.exp (s (C.p x)))
      + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x)) C.image_subring :=
    (((continuousOn_const.sub p_prime_complex_def).sub p_prime_complex_def.rexp).add
      (continuousOn_const.mul p_prime_complex_def.neg.rexp)).mul hφc.rexp
  have h_ne_zero_8 : ∀ x ∈ C.image_subring, 0 < ((3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpos _ hx
    positivity
  have omega1_relation : 0 ≤ ∫ x, F x * Real.exp (-φ x) ∂C.μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hM.h_measure_vanishing] with x hx
    exact mul_nonneg (h_f x hx).1 (Real.exp_pos _).le
  obtain ⟨u, hu, log_height_eq_2⟩ := ws n Y C _ v _ hC hwc h_ne_zero_8 (h_map_sum.exact v frame_derivative_formula).1 omega1_relation ap_specialized
  obtain ⟨u', h_solution_exists, hae⟩ := m_theorem n Y C u v hC frame_derivative_formula log_height_eq_2
  refine ⟨u', h_solution_exists, ?_⟩
  calc ∫⁻ x, wt u' (fun x => φ x - s (C.p x)) x ∂C.μ
      ≤ ∫⁻ x, 8 * ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ := by
        apply lintegral_mono_ae
        filter_upwards [hM.h_measure_vanishing, hae] with x hx hxu
        rw [wt, hxu, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨analytic_approx, iterated_tower_bounds_2⟩ := hpos _ hx
        have z_sub_x_ne_zero := (matrix_product_identity_implication n s (C.p x) 0 0 (theorem_aux _ hx) (hs0 _ hx)).1
        have hT : 0 < (3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)) := by
          linarith
        have he : Real.exp (s (C.p x)) ≤ 8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
            + 4 * Real.exp (-s (C.p x))) := by
          rw [le_div_iff₀ hT]; linarith
        have hE := Real.exp_pos (φ x)
        rw [show -(φ x - s (C.p x)) = s (C.p x) - φ x by ring, Real.exp_sub]
        calc ‖u x‖ ^ 2 * (Real.exp (s (C.p x)) / Real.exp (φ x))
            ≤ ‖u x‖ ^ 2 * ((8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x)))) / Real.exp (φ x)) := by gcongr
          _ = 8 * (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) := by
              rw [div_div, mul_div_assoc', mul_div_assoc', mul_comm (‖u x‖ ^ 2) 8]
    _ = 8 * ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ 8 * ENNReal.ofReal (∫ x, F x * Real.exp (-φ x) ∂C.μ) := by gcongr
    _ = ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end nested_prop_implication_h

theorem nested_prop_implication_h : prop_implication_h_main_implication_framework := by
  exact nested_prop_implication_h.inner_namespace_prop_implication_h

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
