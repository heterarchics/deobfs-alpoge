import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation)

theorem exp_log_identity_main_implication_framework (φ α L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    Real.exp (-(φ + 2 * α)) * L = A * Real.exp (-(φ + α - (Real.log L - α - Real.log A))) := by
  have h : -(φ + α - (Real.log L - α - Real.log A)) =
      -(φ + 2 * α) + Real.log L - Real.log A := by
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hL, Real.exp_log hA]
  field_simp

theorem nonneg_main_implication_framework {m : ℕ} (z : lifting_data_valuation_ring_axioms m) : 0 ≤ squared_norm_sum_main_multivariable_approximation z :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem prop_implication_k_holds : prop_implication_k_main_implication_framework := by
  intro extended_scheme_structure_instance scaled_y0_plus_theta base_implies_target eventually_exists_box_and_function equivariant_adjoint_subring
  obtain ⟨c0, h_exists_basis⟩ := eventually_exists_box_and_function
  refine ⟨Real.toNNReal (2 + 32 * max c0 0), ?_⟩
  intro n Y _ _ C a φ g ε M hC hpc hφ hε0 epsilon_minus_one_mem hg top_val_eq
  haveI := hC.borel
  haveI := hC.second
  haveI := hC.t2
  have hG : C.manifold_structure := extended_scheme_structure_instance.germ (n + 1) Y C hC
  have hM : C.measure_structure_fiber_bundle_lifts_and_structures := extended_scheme_structure_instance.mass (n + 1) Y C hC
  have hF : C.differential_operator_structure := extended_scheme_structure_instance.form (n + 1) Y C hC
  have group_action_jet_smoothness := scaled_y0_plus_theta n a
  have h_analyticity : ∀ z, AnalyticAt ℂ (cross_rel a) z := fun z => (group_action_jet_smoothness.1 z).1
  have hlc : Continuous (cross_rel a) := continuous_iff_continuousAt.2 fun z => (h_analyticity z).continuousAt
  have h_ratio_bound_7 : 0 ≤ max c0 0 := le_max_right _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have h_poly_coeff_nonneg : 0 ≤ squared_norm_sum_main_multivariable_approximation a := nonneg_main_implication_framework a
  set S : Set (lifting_data_valuation_ring_axioms (n + 1)) := C.base ∩ {z | ‖cross_rel a z‖ < ε} with hS
  have hSo : IsOpen S := hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_exists_bound : S ⊆ C.base := inter_subset_left
  have local_smoothness_2 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
  have hCS : (C.restrict_embedding_to_smaller_subalgebra S).good_function_structure_probabilistic_independence_bounds := hG.restrict S hSo h_exists_bound
  have h_log_height_8 : (C.restrict_embedding_to_smaller_subalgebra S).manifold_structure := extended_scheme_structure_instance.germ (n + 1) Y _ hCS
  have bounded_lie_approx : (C.restrict_embedding_to_smaller_subalgebra S).measure_structure_fiber_bundle_lifts_and_structures := extended_scheme_structure_instance.mass (n + 1) Y _ hCS
  obtain ⟨G, v, h_main_cond, h_solution_exists, h_group⟩ := h_exists_basis n Y C a g ε hC hε0 hg
  set κ : lifting_data_valuation_ring_axioms (n + 1) → ℝ := fun z => Real.log (1 + squared_norm_sum_main_multivariable_approximation z) with hκ
  set f : lifting_data_valuation_ring_axioms (n + 1) → ℝ := fun z => Real.log (ε ^ 2 + ‖cross_rel a z‖ ^ 2) with hf
  set K0 : ℝ := Real.log (2 * (1 + squared_norm_sum_main_multivariable_approximation a)) with hK0
  set s : lifting_data_valuation_ring_axioms (n + 1) → ℝ := fun z => (f z - κ z) - K0 with hs
  have h_kappa_eq_sum : ∀ z, ContDiffAt ℝ ∞ κ z ∧ ∀ w, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation κ z w := fun z =>
    (base_implies_target (n + 1) z 1 one_pos).1 (Fin (n + 1)) (fun z => z) fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hfd : ∀ z, ContDiffAt ℝ ∞ f z ∧
      ∀ w, complex_hessian_quadratic_form_main_multivariable_approximation f z w =
        ε ^ 2 * ‖fderiv ℂ (cross_rel a) z w‖ ^ 2 / (ε ^ 2 + ‖cross_rel a z‖ ^ 2) ^ 2 :=
    fun z => (base_implies_target (n + 1) z (ε ^ 2) hε2).2 (cross_rel a) (h_analyticity z)
  have hfl : ∀ z w, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation f z w := fun z w => by rw [(hfd z).2 w]; positivity
  have theorem_aux : ∀ z, ContDiffAt ℝ ∞ s z := fun z =>
    ((hfd z).1.sub (h_kappa_eq_sum z).1).sub contDiffAt_const
  have h_main_hypothesis_2 : ∀ z w, complex_hessian_quadratic_form_main_multivariable_approximation s z w = complex_hessian_quadratic_form_main_multivariable_approximation f z w - complex_hessian_quadratic_form_main_multivariable_approximation κ z w := by
    intro z w
    have h2 : ∀ {q : lifting_data_valuation_ring_axioms (n + 1) → ℝ}, ContDiffAt ℝ ∞ q z → ContDiffAt ℝ 2 q z :=
      fun h => h.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have e1 := extended_scheme_structure_instance.second.cont_diff_product (n + 1) (fun z => f z - κ z) (fun _ => K0) K0 z w
      (h2 ((hfd z).1.sub (h_kappa_eq_sum z).1)) contDiffAt_const
    have e2 := extended_scheme_structure_instance.second.cont_diff_product (n + 1) f κ 0 z w (h2 (hfd z).1) (h2 (h_kappa_eq_sum z).1)
    calc complex_hessian_quadratic_form_main_multivariable_approximation s z w = complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z - κ z) z w - complex_hessian_quadratic_form_main_multivariable_approximation (fun _ => K0) z w := e1.2.1
      _ = complex_hessian_quadratic_form_main_multivariable_approximation f z w - complex_hessian_quadratic_form_main_multivariable_approximation κ z w := by rw [e1.2.2.2.1, sub_zero]; exact e2.2.1
  have hs0 : ∀ z, s z ≤ 0 := by
    intro z
    have hz := nonneg_main_implication_framework z
    have hl := (group_action_jet_smoothness.1 z).2.1
    have h_eps_sq_le_one : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le epsilon_minus_one_mem
    have key : ε ^ 2 + ‖cross_rel a z‖ ^ 2 ≤ (1 + squared_norm_sum_main_multivariable_approximation z) * (2 * (1 + squared_norm_sum_main_multivariable_approximation a)) := by
      nlinarith [mul_nonneg h_poly_coeff_nonneg hz]
    have : f z ≤ κ z + K0 := by
      simp only [hf, hκ, hK0]
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) key
    simp only [hs]; linarith
  set φ' : Y → ℝ := fun x => φ x + κ (C.p x) with hφ'
  have h_base_smooth : ContDiffOn ℝ ∞ κ C.base := fun z _ => (h_kappa_eq_sum z).1.contDiffWithinAt
  have h_pos_zero_two := hF.tag_of φ κ hφ.1 h_base_smooth
  have h_subharmonic : C.smooth_nonneg_potential φ' :=
    ⟨h_pos_zero_two.1, fun x hx w => by
      rw [h_pos_zero_two.2 x hx w]; exact add_nonneg (hφ.2 x hx w) ((h_kappa_eq_sum _).2 w)⟩
  set F : Y → ℝ := (C.p ⁻¹' S).indicator (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
    with h_theta_zero_linear
  set h : Y → ℝ := fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * Real.exp (-φ' x) with hh
  have factorization_eq_2 : (fun x => F x * Real.exp (-φ' x)) = (C.p ⁻¹' S).indicator h := by
    funext x
    exact (Set.indicator_mul_left (C.p ⁻¹' S) (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
      (fun x => Real.exp (-φ' x))).symm
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g (C.p ⁻¹' S) := (h_log_height_8.smooth ℂ g (h_log_height_8.V_smoothness_transfer g hg).1).1
  have hφc : ContinuousOn φ' C.image_subring := (hG.smooth ℝ φ' h_subharmonic.1).1
  have h_preimage_subset : C.p ⁻¹' S ⊆ C.image_subring := preimage_mono h_exists_bound
  have term_uxvmsb : ContinuousOn h (C.p ⁻¹' S) :=
    (continuousOn_const.mul (alg_elem_in_bot_over_alg_closed.norm.pow 2)).mul (hφc.mono h_preimage_subset).neg.rexp
  have monic_proof : AEStronglyMeasurable h (C.μ.restrict (C.p ⁻¹' S)) := (bounded_lie_approx.cont ℝ h term_uxvmsb).1
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (mul_nonneg (div_nonneg h_ratio_bound_7 hε2.le) (sq_nonneg _)) (Real.exp_pos _).le
  have h_linear_map_2 : ∫⁻ x in C.p ⁻¹' S, ENNReal.ofReal (h x) ∂C.μ ≤
      ENNReal.ofReal (max c0 0) * M := by
    have e : ∀ x, ENNReal.ofReal (h x) =
        ENNReal.ofReal (max c0 0 / ε ^ 2) * wt g (φ + C.α) x := by
      intro x
      rw [wt, ← ENNReal.ofReal_mul (div_nonneg h_ratio_bound_7 hε2.le)]
      congr 1
      simp only [hh, mul_assoc]
      rfl
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (max c0 0 / ε ^ 2) * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ
        ≤ ENNReal.ofReal (max c0 0 / ε ^ 2) * (ENNReal.ofReal (ε ^ 2) * M) := by gcongr
      _ = ENNReal.ofReal (max c0 0) * M := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg h_ratio_bound_7 hε2.le),
          div_mul_cancel₀ _ hε2.ne']
  have hhi : IntegrableOn h (C.p ⁻¹' S) C.μ := by
    refine ⟨monic_proof, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall height_bound_with_discriminant_height_and_lattice_definitions)]
    exact lt_of_le_of_lt h_linear_map_2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hint : Integrable (fun x => F x * Real.exp (-φ' x)) C.μ := by
    rw [factorization_eq_2, integrable_indicator_iff local_smoothness_2]; exact hhi
  have existence_special_eigenvector : ∀ x ∈ C.image_subring, 0 ≤ F x ∧ ∀ w, 0 ≤ C.tag_of φ' x w + complex_hessian_quadratic_form_main_multivariable_approximation s (C.p x) w ∧
      ‖prod_mk_2 (v x) w‖ ^ 2 ≤ F x * (C.tag_of φ' x w + complex_hessian_quadratic_form_main_multivariable_approximation s (C.p x) w) := by
    intro x hx
    have hsum : ∀ w, C.tag_of φ' x w + complex_hessian_quadratic_form_main_multivariable_approximation s (C.p x) w = C.tag_of φ x w + complex_hessian_quadratic_form_main_multivariable_approximation f (C.p x) w := by
      intro w; rw [h_pos_zero_two.2 x hx w, h_main_hypothesis_2]; ring
    have hF0 : 0 ≤ F x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (div_nonneg h_ratio_bound_7 hε2.le) (sq_nonneg _)) x
    refine ⟨hF0, fun w => ?_⟩
    rw [hsum w]
    have hpos : 0 ≤ C.tag_of φ x w + complex_hessian_quadratic_form_main_multivariable_approximation f (C.p x) w := add_nonneg (hφ.2 x hx w) (hfl _ w)
    refine ⟨hpos, ?_⟩
    obtain ⟨-, -, h_integrable_9, hb⟩ := h_group x hx
    by_cases hxS : x ∈ C.p ⁻¹' S
    · have h_nonzero_16 : F x = max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 := Set.indicator_of_mem hxS _
      rw [h_nonzero_16]
      calc ‖prod_mk_2 (v x) w‖ ^ 2 ≤ c0 / ε ^ 2 * ‖g x‖ ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation f (C.p x) w := hb w
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation f (C.p x) w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hε2.le) (sq_nonneg _)) (hfl _ w)
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * (C.tag_of φ x w + complex_hessian_quadratic_form_main_multivariable_approximation f (C.p x) w) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg h_ratio_bound_7 hε2.le) (sq_nonneg _))
          linarith [hφ.2 x hx w]
    · have weight_lower_bound : ε ≤ ‖cross_rel a (C.p x)‖ := by
        by_contra hlt
        exact hxS ⟨hx, lt_of_not_ge hlt⟩
      have hp0 : prod_mk_2 (0 : lifting_data_valuation_ring_axioms (n + 1)) w = 0 := by simp [prod_mk_2]
      rw [(h_integrable_9 weight_lower_bound).2, hp0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hF0 hpos
  obtain ⟨u, hu, select_local_pick_structure⟩ := equivariant_adjoint_subring (n + 1) Y C φ' F s v hC hpc h_subharmonic
    (fun z _ => (theorem_aux z).contDiffWithinAt) (fun z _ => hs0 z) h_main_cond hint existence_special_eigenvector
  have h_finite_int_field : ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ' x) ∂C.μ) ≤
      8 * (ENNReal.ofReal (max c0 0) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num), factorization_eq_2, integral_indicator local_smoothness_2,
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall height_bound_with_discriminant_height_and_lattice_definitions), ENNReal.ofReal_ofNat]
    gcongr
  refine ⟨fun x => G x - cross_rel a (C.p x) * u x, h_solution_exists u hu, fun x hx h0 => ?_, ?_⟩
  · obtain ⟨-, hon, -, -⟩ := h_group x hx
    simp only [h0, zero_mul, sub_zero]
    exact hon h0
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Continuous s := continuous_iff_continuousAt.2 fun z => (theorem_aux z).continuousAt
  have huc : ContinuousOn u C.image_subring := (hG.smooth ℂ u hu.1).1
  set h2 : Y → ℝ := fun x => ‖u x‖ ^ 2 * Real.exp (-(φ' x - s (C.p x))) with h_infimum
  have continuous_on_h2 : ContinuousOn h2 C.image_subring :=
    (huc.norm.pow 2).mul (hφc.sub (eval2_homogeneous_scaling_compatible_embedding_lifting.comp hC.cont).continuousOn).neg.rexp
  have h_ae_measurable : AEMeasurable (fun x => ENNReal.ofReal (h2 x)) C.μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hM.cont ℝ h2 continuous_on_h2).1.aemeasurable
  have homogeneous_ideal_mem : 0 ≤ 4 * (1 + squared_norm_sum_main_multivariable_approximation a) := by linarith
  have wt_bound_ae : ∀ᵐ x ∂C.μ, wt (fun x => G x - cross_rel a (C.p x) * u x) (φ + 2 • C.α) x ≤
      2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
        ENNReal.ofReal (4 * (1 + squared_norm_sum_main_multivariable_approximation a)) * ENNReal.ofReal (h2 x) := by
    filter_upwards [hM.h_measure_vanishing] with x hx
    obtain ⟨h_thousand_le, -, h_integrable_9, -⟩ := h_group x hx
    have hαx : 0 ≤ C.α x :=
      Real.log_nonneg (by linarith [nonneg_main_implication_framework (C.p x)])
    have psi_eq_aeval : (φ + 2 • C.α) x = φ x + 2 * C.α x := by
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul]; ring
    set e := Real.exp (-(φ + 2 • C.α) x) with he
    have he0 : 0 < e := Real.exp_pos _
    have hL : 0 < ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2 := by positivity
    have fiber_product_construction : e * (ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2) =
        2 * (1 + squared_norm_sum_main_multivariable_approximation a) * Real.exp (-(φ' x - s (C.p x))) := by
      rw [he, psi_eq_aeval]
      exact exp_log_identity_main_implication_framework _ _ _ _ hL (by linarith)
    have hr : ‖G x - cross_rel a (C.p x) * u x‖ ^ 2 * e ≤
        2 * (‖G x‖ ^ 2 * e) + 4 * (1 + squared_norm_sum_main_multivariable_approximation a) * h2 x := by
      have e1 : ‖G x - cross_rel a (C.p x) * u x‖ ≤ ‖G x‖ + ‖cross_rel a (C.p x)‖ * ‖u x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have e2 : ‖G x - cross_rel a (C.p x) * u x‖ ^ 2 ≤
          2 * ‖G x‖ ^ 2 + 2 * (‖cross_rel a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2) := by
        nlinarith [norm_nonneg (G x - cross_rel a (C.p x) * u x), norm_nonneg (G x),
          mul_nonneg (norm_nonneg (cross_rel a (C.p x))) (norm_nonneg (u x)),
          sq_nonneg (‖G x‖ - ‖cross_rel a (C.p x)‖ * ‖u x‖)]
      calc ‖G x - cross_rel a (C.p x) * u x‖ ^ 2 * e
          ≤ (2 * ‖G x‖ ^ 2 + 2 * (‖cross_rel a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2)) * e :=
            mul_le_mul_of_nonneg_right e2 he0.le
        _ = 2 * (‖G x‖ ^ 2 * e) + 2 * ‖u x‖ ^ 2 * (e * ‖cross_rel a (C.p x)‖ ^ 2) := by ring
        _ ≤ 2 * (‖G x‖ ^ 2 * e) +
              2 * ‖u x‖ ^ 2 * (e * (ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2)) := by
            gcongr; linarith
        _ = 2 * (‖G x‖ ^ 2 * e) + 4 * (1 + squared_norm_sum_main_multivariable_approximation a) * h2 x := by rw [fiber_product_construction, h_infimum]; ring
    have const_fn_bound : ENNReal.ofReal (‖G x‖ ^ 2 * e) ≤ (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x := by
      by_cases hxS : x ∈ C.p ⁻¹' S
      · rw [Set.indicator_of_mem hxS, wt]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_thousand_le 2) _ he0.le (sq_nonneg _)
        rw [he, psi_eq_aeval, Real.exp_le_exp, Pi.add_apply]
        linarith
      · have weight_lower_bound : ε ≤ ‖cross_rel a (C.p x)‖ := by
          by_contra hlt
          exact hxS ⟨hx, lt_of_not_ge hlt⟩
        rw [Set.indicator_of_notMem hxS, (h_integrable_9 weight_lower_bound).1, norm_zero, zero_pow two_ne_zero,
          zero_mul, ENNReal.ofReal_zero]
    calc wt (fun x => G x - cross_rel a (C.p x) * u x) (φ + 2 • C.α) x
        = ENNReal.ofReal (‖G x - cross_rel a (C.p x) * u x‖ ^ 2 * e) := rfl
      _ ≤ ENNReal.ofReal (2 * (‖G x‖ ^ 2 * e) + 4 * (1 + squared_norm_sum_main_multivariable_approximation a) * h2 x) :=
          ENNReal.ofReal_le_ofReal hr
      _ = 2 * ENNReal.ofReal (‖G x‖ ^ 2 * e) +
            ENNReal.ofReal (4 * (1 + squared_norm_sum_main_multivariable_approximation a)) * ENNReal.ofReal (h2 x) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg homogeneous_ideal_mem (by positivity)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul homogeneous_ideal_mem, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hE : ENNReal.ofReal (ε ^ 2) ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hε0.le epsilon_minus_one_mem)
  calc ∫⁻ x, wt (fun x => G x - cross_rel a (C.p x) * u x) (φ + 2 • C.α) x ∂C.μ
      ≤ ∫⁻ x, 2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
          ENNReal.ofReal (4 * (1 + squared_norm_sum_main_multivariable_approximation a)) * ENNReal.ofReal (h2 x) ∂C.μ := lintegral_mono_ae wt_bound_ae
    _ = 2 * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ +
          ENNReal.ofReal (4 * (1 + squared_norm_sum_main_multivariable_approximation a)) *
            ∫⁻ x, wt u (fun x => φ' x - s (C.p x)) x ∂C.μ := by
        rw [lintegral_add_right' _ (h_ae_measurable.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator local_smoothness_2]
        rfl
    _ ≤ 2 * (1 * M) +
          ENNReal.ofReal (4 * (1 + squared_norm_sum_main_multivariable_approximation a)) * (8 * (ENNReal.ofReal (max c0 0) * M)) := by
        gcongr
        · exact top_val_eq.trans (by gcongr)
        · exact select_local_pick_structure.trans h_finite_int_field
    _ = ENNReal.ofReal (2 + 4 * (1 + squared_norm_sum_main_multivariable_approximation a) * (8 * max c0 0)) * M := by
        rw [one_mul, ← ENNReal.ofReal_ofNat 8, ← mul_assoc (ENNReal.ofReal 8),
          ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul homogeneous_ideal_mem,
          ← ENNReal.ofReal_ofNat 2, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg homogeneous_ideal_mem (by positivity))]
    _ ≤ ENNReal.ofReal (2 + 32 * max c0 0) * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith
    _ = _ := rfl

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
