import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace norm_properties_and_chart_restrictions

open MeasureTheory Set Filter Topology
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom)

theorem sq_le_pow_three {P M D : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * D) : P ^ 2 ≤ M * D := by
  rcases hP.eq_or_lt with rfl | hP
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hM.eq_or_lt with rfl | hM
  · exfalso
    have h1 := h ((D + 1) / P) (by positivity)
    rw [mul_zero, zero_add, inv_div] at h1
    have h2 : P / (D + 1) * D < P := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (P / M) (by positivity)
    rw [inv_div, div_mul_cancel₀ _ hM.ne'] at h1
    have h2 : P ≤ M / P * D := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hP] at h2
    nlinarith

theorem limit_from_epsilon_bound {X R c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X ≤ R + ε * c) : X ≤ R := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hc' : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : 0 < (X - R) / (2 * max c 1) := div_pos (by linarith) (by positivity)
  have hε : 0 < min 1 ((X - R) / (2 * max c 1)) := lt_min one_pos hq
  have h1 := h _ hε (min_le_left _ _)
  have h2 : min 1 ((X - R) / (2 * max c 1)) * c ≤ min 1 ((X - R) / (2 * max c 1)) * max c 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have h3 : min 1 ((X - R) / (2 * max c 1)) * max c 1 ≤ (X - R) / 2 := by
    calc min 1 ((X - R) / (2 * max c 1)) * max c 1
        ≤ (X - R) / (2 * max c 1) * max c 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hc'.le
      _ = (X - R) / 2 := by field_simp
  linarith

theorem complexified_derivative_congr {n : ℕ} {f g : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (v : complex_vector_main_multivariable_approximation n) :
    complex_derivative_of_real f y v = complex_derivative_of_real g y v := by
  have h' : (fun z => (f z : ℂ)) =ᶠ[𝓝 y] fun z => (g z : ℂ) := h.mono fun z hz => by simp [hz]
  simp only [complex_derivative_of_real, main_multivariable_approximation.pderiv_addMonoidHom, h'.fderiv_eq]

theorem squared_norm_continuous_on_complex_vectors {n : ℕ} : Continuous (fun v : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation v) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem cone_squared_norm_nonnegativity {n : ℕ} (v : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem sum_sq_zero {n : ℕ} : squared_norm_sum_main_multivariable_approximation (0 : complex_vector_main_multivariable_approximation n) = 0 := by
  simp [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation]

section
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} (C : measurable_fibration_structure Y n)
  {W : Set (complex_vector_main_multivariable_approximation n)}

theorem restrict_chart_preserves_manifold (hW : W ⊆ C.base) {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y}
    (h : (C.mk_chart_data W).local_section O σ) : C.local_section O σ :=
  ⟨h.1, h.2.1.trans hW, h.2.2.1, h.2.2.2⟩

theorem restrict_preserves_smooth_section (hW : W ⊆ C.base) {v : Y → complex_vector_main_multivariable_approximation n} (h : C.ring_like_structure_on_relation v) :
    (C.mk_chart_data W).ring_like_structure_on_relation v :=
  fun O σ hs => h O σ (restrict_chart_preserves_manifold C hW hs)

theorem restrict_preserves_smooth_pair (hW : W ⊆ C.base) {a : Y → complex_vector_main_multivariable_approximation n} {b : Y → ℂ} (h : C.is_holomorphic_pair a b) :
    (C.mk_chart_data W).is_holomorphic_pair a b :=
  fun O σ hs => h O σ (restrict_chart_preserves_manifold C hW hs)

omit [TopologicalSpace Y] in
theorem restrict_preserves_bounded_function (hW : W ⊆ C.base) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} (h : C.smooth_lift_on_base f) : (C.mk_chart_data W).smooth_lift_on_base f :=
  fun x hx => h x (hW hx)

end

theorem rank_bound_induction : prop_implication_e_main_implication_framework := by
  intro full_closure_structure_instance h_zero_locus_line h_irreducible_decomp height_bound_witness theta_in_nonunits n Y _ _ C φ F τ A v hC hB hφ hτ hA h_result_5 fatou_component hFi hH a K ha hK
  have type_g := full_closure_structure_instance.germ n Y C hC
  have bounded_integral_matrix := full_closure_structure_instance.mass n Y C hC
  have tangent_space_structure := full_closure_structure_instance.form n Y C hC
  have closure_instance := full_closure_structure_instance.second
  obtain ⟨hKc, h_param_ineq, ha0⟩ := hK
  obtain ⟨ValuationDivisibilityCondition, W, τ', h_order_monotone, h_is_open_w, hKG, h_dim_bound_4, w_continuous_on, coeff_sum_bounded, h_extra_43, h_extra_47, hκ⟩ :=
    h_zero_locus_line n C.base K τ hB hKc h_param_ineq hτ (fun y hy => (h_result_5 y hy).1)
  have hW : W ⊆ C.base := subset_closure.trans coeff_sum_bounded
  have hC' : (C.mk_chart_data W).good_function_structure_probabilistic_independence_bounds := type_g.restrict W h_is_open_w hW
  have mass_instance := full_closure_structure_instance.mass n Y (C.mk_chart_data W) hC'
  have hμ' : (C.mk_chart_data W).μ = C.μ.restrict (C.p ⁻¹' W) := rfl
  have hL : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.base_preimage →
      ∀ q, MemLp g q (C.mk_chart_data W).μ :=
    fun E _ g hg => ((bounded_integral_matrix.cont E g hg).2.2 W h_is_open_w w_continuous_on coeff_sum_bounded).2
  have phi_comp_i_eq_s : C.smooth_lift_on_base φ := hφ.1
  have hφc : ContinuousOn φ C.base_preimage := (type_g.smooth ℝ φ phi_comp_i_eq_s).1
  have hvs : C.smooth_lift_on_base v := (tangent_space_structure.exact v fatou_component).1
  have h_v_cond : C.ring_like_structure_on_relation v := (tangent_space_structure.exact v fatou_component).2
  have hvc : ContinuousOn v C.base_preimage := (type_g.smooth (complex_vector_main_multivariable_approximation n) v hvs).1
  have hac : ContinuousOn a C.base_preimage := (type_g.smooth (complex_vector_main_multivariable_approximation n) a ha).1
  obtain ⟨hbs, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_derivative_bound_2⟩ := tangent_space_structure.monomial_weight a ha
  have corollary_Q : ∀ x ∈ C.base_preimage, C.p x ∉ K → C.monomial_weight a x = 0 := (h_derivative_bound_2 K ⟨hKc, h_param_ineq, ha0⟩).2.2
  have hbc : ContinuousOn (C.monomial_weight a) C.base_preimage := (type_g.smooth ℂ (C.monomial_weight a) hbs).1
  have hpc : ∀ (g : complex_vector_main_multivariable_approximation n → ℝ), ContinuousOn g C.base → ContinuousOn (fun x => g (C.p x)) C.base_preimage :=
    fun g hg => hg.comp hC.cont.continuousOn (fun x hx => hx)
  have h_scaling_factor := hpc τ hτ.continuousOn
  have h_chart_def := hpc A hA
  set P := ‖∫ x, shifted_pair (v x) (a x) ∂C.μ‖ with hP
  set M := ∫ x, F x * Real.exp (-φ x) ∂C.μ with hM
  set norm_quotient_bound := ∫ x, ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ with hD0
  set is_admissible_triple_idempotent_eigenvalue_bounds := ∫ x, squared_norm_sum_main_multivariable_approximation (a x) * Real.exp (φ x) ∂(C.mk_chart_data W).μ with analytic_at_m
  set V := ∫ x, squared_norm_sum_main_multivariable_approximation (v x) * Real.exp (-φ x) ∂(C.mk_chart_data W).μ with hV
  have omega1_relation : 0 ≤ M := integral_nonneg_of_ae <| bounded_integral_matrix.h_measure_vanishing.mono fun x hx =>
    mul_nonneg (hH x hx).1 (Real.exp_pos _).le
  have h_norm_pos_4 : 0 ≤ norm_quotient_bound := integral_nonneg_of_ae <| bounded_integral_matrix.h_measure_vanishing.mono fun x hx => by
    have := h_result_5 (C.p x) hx
    dsimp only [Pi.zero_apply]
    have : 0 < τ (C.p x) + A (C.p x) := by linarith
    positivity
  have h_meromorphic_entries : ∫ x, shifted_pair (v x) (a x) ∂C.μ = ∫ x, shifted_pair (v x) (a x) ∂(C.mk_chart_data W).μ := by
    rw [hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [bounded_integral_matrix.h_measure_vanishing] with x hx hxW
    have : a x = 0 := ha0 x hx fun hxK => hxW (h_dim_bound_4 (hKG hxK))
    simp [this, shifted_pair]
  have h_norm_quotient : norm_quotient_bound = ∫ x, ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))
      ∂(C.mk_chart_data W).μ := by
    rw [hD0, hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [bounded_integral_matrix.h_measure_vanishing] with x hx hxW
    have : C.monomial_weight a x = 0 := corollary_Q x hx fun hxK => hxW (h_dim_bound_4 (hKG hxK))
    simp [this]
  have h_mul_in_ideal : ∫ x, F x * Real.exp (-φ x) ∂(C.mk_chart_data W).μ ≤ M := by
    rw [hμ']
    exact setIntegral_le_integral hFi (bounded_integral_matrix.h_measure_vanishing.mono fun x hx =>
      mul_nonneg (hH x hx).1 (Real.exp_pos _).le)
  have v_continuous_on : Integrable (fun x => squared_norm_sum_main_multivariable_approximation (v x) * Real.exp (-φ x)) (C.mk_chart_data W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((squared_norm_continuous_on_complex_vectors.comp_continuousOn hvc).mul
      (Real.continuous_exp.comp_continuousOn hφc.neg)) 1)
  have integrable_triangular : Integrable (fun x => ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)))
      (C.mk_chart_data W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((hbc.norm.pow 2).mul ((h_scaling_factor.add h_chart_def).mul
      (Real.continuous_exp.comp_continuousOn hφc))) 1)
  have h_remaining_3 : Integrable (fun x => F x * Real.exp (-φ x)) (C.mk_chart_data W).μ := by
    rw [hμ']; exact hFi.restrict
  have key : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      2 * P ≤ t * M + t⁻¹ * norm_quotient_bound + ε * ((t⁻¹ + 1) * is_admissible_triple_idempotent_eigenvalue_bounds + V) := by
    intro t ht ε hε epsilon_minus_one_mem
    obtain ⟨κ, hκs, h_kappa_3, h_constants, h_kappa_bound⟩ := hκ (ε ^ 2) (by positivity)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Y → ℝ, ψ = fun x => φ x + κ (C.p x) := ⟨_, rfl⟩
    have psi_eq_aeval : ∀ x, ψ x = φ x + κ (C.p x) := fun x => by rw [hψ]
    obtain ⟨hψs, tangent_space_bound⟩ := tangent_space_structure.tag_of φ κ phi_comp_i_eq_s hκs
    rw [← hψ] at hψs tangent_space_bound
    have h_compact_support_3 : ContinuousOn ψ C.base_preimage := (type_g.smooth ℝ ψ hψs).1
    obtain ⟨c, hc⟩ := ((bounded_integral_matrix.cont ℝ ψ h_compact_support_3).2.2 W h_is_open_w w_continuous_on coeff_sum_bounded).1
    have h_property_5 : AEStronglyMeasurable ψ (C.mk_chart_data W).μ := by
      rw [hμ']; exact (bounded_integral_matrix.cont ℝ ψ h_compact_support_3).1.restrict
    have h_psi_compat : ∀ x ∈ C.base_preimage, C.p x ∈ K → ψ x = φ x := fun x _ hxK => by
      rw [psi_eq_aeval, h_kappa_3 _ hxK, add_zero]
    obtain ⟨α, top_val_lt_top, alpha_zero_outside, h_derivative_alpha, alpha_n_bound, h_alpha_eq_p⟩ := h_irreducible_decomp n Y (C.mk_chart_data W) ψ c a v (C.monomial_weight a) hC'
      (h_compact_support_3.mono fun x hx => hW hx) (fun x hx => by simpa [Real.norm_eq_abs] using hc x hx)
      (hL _ a hac 2) (restrict_preserves_smooth_pair C hW homogeneous_poly_eval_bound_galois_valuation_analytic_structure) (hL _ v hvc 2) (restrict_preserves_smooth_section C hW h_v_cond)
    obtain ⟨d_is_integral, h_obtain_mid⟩ := height_bound_witness n Y (C.mk_chart_data W) ψ τ' α (C.monomial_weight a) hC' (restrict_preserves_bounded_function C hW hψs)
      h_extra_43 top_val_lt_top (hL _ _ hbc 2) alpha_zero_outside h_derivative_alpha
    have h_integrable_5 : Integrable (fun x => log_matrix_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.monomial_weight a x))
        (C.mk_chart_data W).μ := d_is_integral
    have h_integral_nonpos : ∫ x, log_matrix_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.monomial_weight a x) ∂(C.mk_chart_data W).μ ≤ 0 :=
      h_obtain_mid
    have alpha_eq_zero : Integrable (fun x => squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x)) (C.mk_chart_data W).μ := by
      have h1 : Integrable (fun x => squared_norm_sum_main_multivariable_approximation (α x)) (C.mk_chart_data W).μ := by
        have h_alpha_snd := top_val_lt_top.aestronglyMeasurable
        refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm h_alpha_snd).mp top_val_lt_top).const_mul n)
          (squared_norm_continuous_on_complex_vectors.comp_aestronglyMeasurable h_alpha_snd) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (cone_squared_norm_nonnegativity _)]
        exact (full_closure_structure_instance.first.bound n (fun _ => 0) 0 (α x) 0).2.2.2
      refine h1.mul_bdd (c := Real.exp c)
        (Real.continuous_exp.comp_aestronglyMeasurable h_property_5.neg) ?_
      filter_upwards [mass_instance.h_measure_vanishing] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := hc x hx
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (ψ x)]
    have h_integral_nonneg_2 : 0 ≤ ∫ x, squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x) ∂(C.mk_chart_data W).μ :=
      integral_nonneg fun x => mul_nonneg (cone_squared_norm_nonnegativity _) (Real.exp_pos _).le
    have weight_submodule_mem : ∫ x, squared_norm_sum_main_multivariable_approximation (a x) * Real.exp (ψ x) ∂(C.mk_chart_data W).μ = is_admissible_triple_idempotent_eigenvalue_bounds := by
      rw [analytic_at_m]
      refine integral_congr_ae ?_
      filter_upwards [mass_instance.h_measure_vanishing] with x hx
      by_cases hxK : C.p x ∈ K
      · rw [h_psi_compat x (hW hx) hxK]
      · simp [ha0 x (hW hx) hxK, sum_sq_zero]
    have existence_special_eigenvector : ∀ x ∈ (C.mk_chart_data W).base_preimage, 2 * ‖shifted_pair (v x) (Real.exp (-ψ x) • α x)‖ ≤
        t * (F x * Real.exp (-φ x)) + t⁻¹ * (log_matrix_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.monomial_weight a x) +
          ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x)) + ε * (squared_norm_sum_main_multivariable_approximation (v x) * Real.exp (-φ x)) := by
      intro x hxW
      have hx : x ∈ C.base_preimage := hW hxW
      have hy : (ψ ∘ C.sec x) (C.p x) = ψ x := by rw [Function.comp_apply, type_g.sec_eq_self x hx]
      obtain ⟨hF0, hQ⟩ := hH x hx
      have tau_nonneg_2 : 0 ≤ τ' (C.p x) := h_extra_43.2.2.2 _
      have tag_eq_approx : C.tag_of ψ x (α x) = C.tag_of φ x (α x) + complex_hessian_quadratic_form_main_multivariable_approximation κ (C.p x) (α x) := tangent_space_bound x hx (α x)
      obtain ⟨h_nonneg_expression, component_bound⟩ := h_constants (C.p x) hx
      have fourier_parity : 0 ≤ (t⁻¹ * ε ^ 2 + ε) * (squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x)) := by
        have := cone_squared_norm_nonnegativity (α x); positivity
      have implies_euclidean_plane : 0 ≤ ε * (squared_norm_sum_main_multivariable_approximation (v x) * Real.exp (-φ x)) := by
        have := cone_squared_norm_nonnegativity (v x); positivity
      have lie_adj_intertwining : 0 ≤ t * (F x * Real.exp (-φ x)) := by positivity
      by_cases h_g_def : C.p x ∈ ValuationDivisibilityCondition
      · have aeval_height_bound_height_valuation_bounds : τ' =ᶠ[𝓝 (C.p x)] τ := eventuallyEq_of_mem (h_order_monotone.mem_nhds h_g_def) h_extra_47
        have h_tau_ne_zero : τ' (C.p x) = τ (C.p x) := h_extra_47 h_g_def
        have hlv : complex_hessian_quadratic_form_main_multivariable_approximation τ' (C.p x) (α x) = complex_hessian_quadratic_form_main_multivariable_approximation τ (C.p x) (α x) :=
          (closure_instance.deriv_prop n τ' τ (C.p x) (α x)).2 aeval_height_bound_height_valuation_bounds
        have hrd : complex_derivative_of_real τ' (C.p x) (α x) = complex_derivative_of_real τ (C.p x) (α x) := complexified_derivative_congr aeval_height_bound_height_valuation_bounds _
        have h1 := (theta_in_nonunits n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.monomial_weight a x) (F x) (A (C.p x))
          (C.tag_of φ x (α x)) (φ x) t ε ht hε hF0 tau_nonneg_2
          (show C.tag_of φ x (α x) ≤ C.tag_of ψ x (α x) by rw [tag_eq_approx]; linarith [component_bound (α x)])
          (by rw [hy, psi_eq_aeval]; linarith)).1 (h_result_5 _ hx).2
          (by rw [h_tau_ne_zero, hlv, hrd]; exact (hQ (α x)).1) (by rw [h_tau_ne_zero, hlv, hrd]; exact (hQ (α x)).2)
        rw [hy, h_tau_ne_zero] at h1
        have hbe : ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (ψ x)) =
            ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) := by
          by_cases hxK : C.p x ∈ K
          · rw [h_psi_compat x hx hxK]
          · simp [corollary_Q x hx hxK]
        rw [hbe] at h1
        linarith
      · have h_in_w_minus_val : C.p x ∈ W \ ValuationDivisibilityCondition := ⟨hxW, h_g_def⟩
        have hbx : C.monomial_weight a x = 0 := corollary_Q x hx fun hxK => h_g_def (hKG hxK)
        obtain ⟨h_kappa_2, kappa_bound⟩ := h_kappa_bound _ h_in_w_minus_val
        have h2 := (theta_in_nonunits n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.monomial_weight a x) (F x) (A (C.p x))
          (complex_hessian_quadratic_form_main_multivariable_approximation κ (C.p x) (α x)) (φ x) t ε ht hε hF0 tau_nonneg_2
          (show complex_hessian_quadratic_form_main_multivariable_approximation κ (C.p x) (α x) ≤ C.tag_of ψ x (α x) by
            rw [tag_eq_approx]; linarith [hφ.2 x hx (α x)])
          (by rw [hy, psi_eq_aeval]; linarith)).2 (kappa_bound (α x)) (by
            rw [hy, psi_eq_aeval, neg_add, Real.exp_add]
            have := mul_le_mul_of_nonneg_left h_kappa_2 (Real.exp_pos (-φ x)).le
            linarith)
        rw [hy] at h2
        rw [hbx]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero]
        linarith
    have hmi : Integrable (fun x => t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (log_matrix_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.monomial_weight a x) +
          ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x)) + ε * (squared_norm_sum_main_multivariable_approximation (v x) * Real.exp (-φ x)))
        (C.mk_chart_data W).μ :=
      (((h_remaining_3.const_mul t).add ((h_integrable_5.add integrable_triangular).const_mul t⁻¹)).add (alpha_eq_zero.const_mul _)).add
        (v_continuous_on.const_mul ε)
    have hmono : 2 * P ≤ ∫ x, (t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (log_matrix_defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.monomial_weight a x) +
          ‖C.monomial_weight a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x)) + ε * (squared_norm_sum_main_multivariable_approximation (v x) * Real.exp (-φ x)))
        ∂(C.mk_chart_data W).μ := by
      rw [hP, h_meromorphic_entries, h_alpha_eq_p]
      calc 2 * ‖∫ x, shifted_pair (v x) (Real.exp (-ψ x) • α x) ∂(C.mk_chart_data W).μ‖
          ≤ 2 * ∫ x, ‖shifted_pair (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.mk_chart_data W).μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
        _ = ∫ x, 2 * ‖shifted_pair (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.mk_chart_data W).μ :=
            (integral_const_mul _ _).symm
        _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hmi
            (mass_instance.h_measure_vanishing.mono existence_special_eigenvector)
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add h_integrable_5 integrable_triangular, ← h_norm_quotient] at hmono
    any_goals first
      | exact ((h_remaining_3.const_mul t).add ((h_integrable_5.add integrable_triangular).const_mul t⁻¹)).add (alpha_eq_zero.const_mul _)
      | exact v_continuous_on.const_mul ε
      | exact (h_remaining_3.const_mul t).add ((h_integrable_5.add integrable_triangular).const_mul t⁻¹)
      | exact alpha_eq_zero.const_mul _
      | exact h_remaining_3.const_mul t
      | exact (h_integrable_5.add integrable_triangular).const_mul t⁻¹
    have s1 := mul_le_mul_of_nonneg_left h_mul_in_ideal ht.le
    have s2 := mul_le_mul_of_nonneg_left h_integral_nonpos (inv_nonneg.2 ht.le)
    have hk : t⁻¹ * ε ^ 2 + ε ≤ ε * (t⁻¹ + 1) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [inv_nonneg.2 ht.le]
    have main_theorem_chain_2_main_implication_chains := mul_le_mul hk (alpha_n_bound.trans weight_submodule_mem.le) h_integral_nonneg_2 (by positivity)
    nlinarith
  have graded_eigenvector_fixed : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * norm_quotient_bound := fun t ht =>
    limit_from_epsilon_bound (key t ht)
  exact sq_le_pow_three (norm_nonneg _) omega1_relation h_norm_pos_4 graded_eigenvector_fixed

end norm_properties_and_chart_restrictions

theorem norm_properties_and_chart_restrictions : prop_implication_e_main_implication_framework := by
  exact norm_properties_and_chart_restrictions.rank_bound_induction

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
