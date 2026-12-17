import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace main_result_prop_implication_j

open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation minimal_poly_product complex_holomorphic_derivative standard_basis_vector_main_multivariable_approximation)
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate ContDiff

theorem holomorphic_derivative_vanishes_at_differentiable_point {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    complex_holomorphic_derivative f z v = 0 := by
  unfold main_multivariable_approximation.complex_holomorphic_derivative
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

theorem vanishes_for_constant {m : ℕ} (c : ℂ) (y v : lifting_data_valuation_ring_axioms m) : complex_holomorphic_derivative (fun _ => c) y v = 0 := by
  simp [main_multivariable_approximation.complex_holomorphic_derivative]

theorem vanishes_for_nonvanishing_affine {h : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ z : ℂ, ε / 2 ≤ ‖z‖ → 1 + z * h z = 0) {z : ℂ} (hz' : ε / 2 < ‖z‖) :
    complex_holomorphic_derivative h z 1 = 0 := by
  have norm_nonneg_z : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz'
    linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : h =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz'] with w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have := hz w hw.le
    field_simp
    linear_combination this
  have hd : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z := (differentiableAt_inv norm_nonneg_z).neg
  have := holomorphic_derivative_vanishes_at_differentiable_point hd 1
  unfold main_multivariable_approximation.complex_holomorphic_derivative at this ⊢
  rwa [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq]

theorem vanishes_for_basis_direction (hF : directional_derivative_properties) {m : ℕ} {f : lifting_data_valuation_ring_axioms m → ℂ} {y : lifting_data_valuation_ring_axioms m}
    (hf : DifferentiableAt ℂ f y) (j : Fin m) : complex_holomorphic_derivative f y (standard_basis_vector_main_multivariable_approximation j) = 0 := by
  have := (hF.V_smoothness_transfer m f y (hf.restrictScalars ℝ)).1 hf
  exact congrFun this j

theorem continuous_linear_map_basis_expansion_holomorphic_derivative_vanishing {m : ℕ} (F : lifting_data_valuation_ring_axioms m →L[ℂ] ℂ) (w : lifting_data_valuation_ring_axioms m) :
    F w = ∑ j, w j * F (standard_basis_vector_main_multivariable_approximation j) := by
  conv_lhs => rw [show w = ∑ j, w j • standard_basis_vector_main_multivariable_approximation j by
    ext i
    simp [main_multivariable_approximation.standard_basis_vector_main_multivariable_approximation, Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem h_vanishes_on_U : prop_implication_j_main_implication_framework := by
  intro K h_k_bound_2 h_zero_locus_line hLog
  obtain ⟨c0, hc0⟩ := h_zero_locus_line
  refine ⟨4 * c0 ^ 2, ?_⟩
  intro n Y _ _ C a g ε hC hε hg
  obtain ⟨h, hh, h_diff_3⟩ := hc0 ε hε
  have hF : directional_derivative_properties := K.first
  have inverse_in_a_prime : ∀ z, AnalyticAt ℂ (cross_rel a) z := fun z => ((h_k_bound_2 n a).1 z).1
  have h_log_d_le_e : ∀ z, DifferentiableAt ℂ (cross_rel a) z := fun z => (inverse_in_a_prime z).differentiableAt
  have l_eq_x : ∀ z, DifferentiableAt ℝ (cross_rel a) z := fun z => (h_log_d_le_e z).restrictScalars ℝ
  have hlc : Continuous (cross_rel a) := continuous_iff_continuousAt.2 fun z => (h_log_d_le_e z).continuousAt
  have h_kernel_2 : ∀ z, ContDiffAt ℝ ∞ (cross_rel a) z := fun z => ((inverse_in_a_prime z).contDiffAt).restrict_scalars ℝ
  have h_not_in_bounds : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  have h_height_axiom : ∀ z, ContDiffAt ℝ ∞ (fun z => h (cross_rel a z)) z := fun z => hh.contDiffAt.comp z (h_kernel_2 z)
  have comp_matrix_eq : ∀ z, DifferentiableAt ℝ (fun z => h (cross_rel a z)) z := fun z => (h_not_in_bounds _).comp z (l_eq_x z)
  have moller_character_formula : ∀ z : ℂ, ε / 2 < ‖z‖ → complex_holomorphic_derivative h z 1 = 0 :=
    fun z hz => vanishes_for_nonvanishing_affine hε (fun w hw => (h_diff_3 w).2.2 hw) hz
  have hchain : ∀ y (j : Fin (n + 1)), complex_holomorphic_derivative (fun z => h (cross_rel a z)) y (standard_basis_vector_main_multivariable_approximation j) =
      complex_holomorphic_derivative h (cross_rel a y) 1 * conj (fderiv ℂ (cross_rel a) y (standard_basis_vector_main_multivariable_approximation j)) :=
    fun y j => hF.chain (n + 1) h (cross_rel a) y (standard_basis_vector_main_multivariable_approximation j) (h_not_in_bounds _) (h_log_d_le_e y)
  have h_extra_79 := K.germ (n + 1) Y C hC
  have hSo : IsOpen (C.base ∩ {z | ‖cross_rel a z‖ < ε}) :=
    hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_log_height_8 := K.germ (n + 1) Y _ (h_extra_79.restrict _ hSo inter_subset_left)
  have hgA : ∀ x ∈ C.image_subring, ‖cross_rel a (C.p x)‖ < ε →
      AnalyticAt ℂ (fun z => g (C.sec x z)) (C.p x) :=
    fun x hx hlt => (h_log_height_8.V_smoothness_transfer g hg).2.1 x (show C.p x ∈ C.base ∩ {z | ‖cross_rel a z‖ < ε} from ⟨hx, hlt⟩)
  have h_k_g_snd : ∀ y, ε ≤ ‖cross_rel a y‖ → ∀ᶠ ξ in 𝓝 y, ε / 2 < ‖cross_rel a ξ‖ := fun y hy =>
    continuousAt_const.eventually_lt (continuous_norm.comp hlc).continuousAt (by linarith)
  refine ⟨fun x => (1 + cross_rel a (C.p x) * h (cross_rel a (C.p x))) * g x,
    fun x j => g x * complex_holomorphic_derivative h (cross_rel a (C.p x)) 1 * conj (fderiv ℂ (cross_rel a) (C.p x) (standard_basis_vector_main_multivariable_approximation j)),
    ?_, ?_, ?_⟩
  · intro x hx
    have hsn := h_extra_79.sec_vanishing x hx
    by_cases hlt : ‖cross_rel a (C.p x)‖ < ε
    · refine ⟨fun z => g (C.sec x z) * h (cross_rel a z), ?_⟩
      filter_upwards [(hgA x hx hlt).eventually_analyticAt, hsn] with ξ h_in_or_inv hξ
      refine ⟨(h_in_or_inv.contDiffAt.restrict_scalars ℝ).mul (h_height_axiom ξ), ?_⟩
      funext j
      have hA : DifferentiableAt ℝ (fun z => g (C.sec x z)) ξ :=
        h_in_or_inv.differentiableAt.restrictScalars ℝ
      show complex_holomorphic_derivative _ ξ (standard_basis_vector_main_multivariable_approximation j) = g (C.sec x ξ) * complex_holomorphic_derivative h (cross_rel a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (cross_rel a) (C.p (C.sec x ξ)) (standard_basis_vector_main_multivariable_approximation j))
      rw [(hF.ring (n + 1) (fun z => g (C.sec x z)) (fun z => h (cross_rel a z)) ξ (standard_basis_vector_main_multivariable_approximation j) hA
        (comp_matrix_eq ξ)).2.2.2.2.2, hchain, vanishes_for_basis_direction hF h_in_or_inv.differentiableAt, hξ.2.1]
      ring
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [h_k_g_snd _ (not_lt.1 hlt), hsn] with ξ hξ h_choose_20
      refine ⟨contDiffAt_const, ?_⟩
      funext j
      show complex_holomorphic_derivative _ ξ (standard_basis_vector_main_multivariable_approximation j) = g (C.sec x ξ) * complex_holomorphic_derivative h (cross_rel a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (cross_rel a) (C.p (C.sec x ξ)) (standard_basis_vector_main_multivariable_approximation j))
      rw [vanishes_for_constant, h_choose_20.2.1, moller_character_formula _ hξ]
      simp
  · intro u hu x hx
    have hsn := h_extra_79.sec_vanishing x hx
    have homogeneous_component_id : C.sec x (C.p x) = x := h_extra_79.sec_eq_self x hx
    have h_u_le_d : DifferentiableAt ℝ (fun z => u (C.sec x z)) (C.p x) :=
      (hu.1 x hx).differentiableAt (by simp)
    have holo_deriv_eq : ∀ j, complex_holomorphic_derivative (fun z => u (C.sec x z)) (C.p x) (standard_basis_vector_main_multivariable_approximation j) =
        g x * complex_holomorphic_derivative h (cross_rel a (C.p x)) 1 * conj (fderiv ℂ (cross_rel a) (C.p x) (standard_basis_vector_main_multivariable_approximation j)) :=
      fun j => congrFun (hu.2 x hx) j
    have hlu : ∀ j, complex_holomorphic_derivative (fun z => cross_rel a z * u (C.sec x z)) (C.p x) (standard_basis_vector_main_multivariable_approximation j) =
        cross_rel a (C.p x) * (g x * complex_holomorphic_derivative h (cross_rel a (C.p x)) 1 *
          conj (fderiv ℂ (cross_rel a) (C.p x) (standard_basis_vector_main_multivariable_approximation j))) := by
      intro j
      rw [(hF.ring (n + 1) (cross_rel a) (fun z => u (C.sec x z)) (C.p x) (standard_basis_vector_main_multivariable_approximation j) (l_eq_x _)
        h_u_le_d).2.2.2.2.2, holo_deriv_eq, vanishes_for_basis_direction hF (h_log_d_le_e _)]
      ring
    show DifferentiableAt ℂ (fun z => (1 + cross_rel a (C.p (C.sec x z)) * h (cross_rel a (C.p (C.sec x z)))) *
      g (C.sec x z) - cross_rel a (C.p (C.sec x z)) * u (C.sec x z)) (C.p x)
    by_cases hlt : ‖cross_rel a (C.p x)‖ < ε
    · have hA := hgA x hx hlt
      have h_coeff_bounded_2 : DifferentiableAt ℝ (fun z => g (C.sec x z)) (C.p x) :=
        hA.differentiableAt.restrictScalars ℝ
      have h1 : DifferentiableAt ℝ (fun z => 1 + cross_rel a z * h (cross_rel a z)) (C.p x) :=
        ((l_eq_x _).mul (comp_matrix_eq _)).const_add 1
      have hk : DifferentiableAt ℝ (fun z => (1 + cross_rel a z * h (cross_rel a z)) * g (C.sec x z) -
          cross_rel a z * u (C.sec x z)) (C.p x) := (h1.mul h_coeff_bounded_2).sub ((l_eq_x _).mul h_u_le_d)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.V_smoothness_transfer (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show complex_holomorphic_derivative _ (C.p x) (standard_basis_vector_main_multivariable_approximation j) = 0
        rw [(hF.ring (n + 1) (fun z => (1 + cross_rel a z * h (cross_rel a z)) * g (C.sec x z))
            (fun z => cross_rel a z * u (C.sec x z)) (C.p x) (standard_basis_vector_main_multivariable_approximation j) (h1.mul h_coeff_bounded_2)
            ((l_eq_x _).mul h_u_le_d)).2.2.2.1, hlu,
          (hF.ring (n + 1) (fun z => 1 + cross_rel a z * h (cross_rel a z)) (fun z => g (C.sec x z)) (C.p x)
            (standard_basis_vector_main_multivariable_approximation j) h1 h_coeff_bounded_2).2.2.2.2.2,
          (hF.ring (n + 1) (fun _ => 1) (fun z => cross_rel a z * h (cross_rel a z)) (C.p x) (standard_basis_vector_main_multivariable_approximation j)
            (differentiableAt_const _) ((l_eq_x _).mul (comp_matrix_eq _))).2.1,
          (hF.ring (n + 1) (cross_rel a) (fun z => h (cross_rel a z)) (C.p x) (standard_basis_vector_main_multivariable_approximation j) (l_eq_x _)
            (comp_matrix_eq _)).2.2.2.2.2,
          vanishes_for_constant, vanishes_for_basis_direction hF hA.differentiableAt, vanishes_for_basis_direction hF (h_log_d_le_e _), hchain, homogeneous_component_id]
        ring
      · filter_upwards [hsn] with ξ hξ
        rw [hξ.2.1]
    · have hk : DifferentiableAt ℝ (fun z => 0 - cross_rel a z * u (C.sec x z)) (C.p x) :=
        (differentiableAt_const _).sub ((l_eq_x _).mul h_u_le_d)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.V_smoothness_transfer (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show complex_holomorphic_derivative _ (C.p x) (standard_basis_vector_main_multivariable_approximation j) = 0
        rw [(hF.ring (n + 1) (fun _ => 0) (fun z => cross_rel a z * u (C.sec x z)) (C.p x) (standard_basis_vector_main_multivariable_approximation j)
          (differentiableAt_const _) ((l_eq_x _).mul h_u_le_d)).2.2.2.1, hlu, vanishes_for_constant,
          moller_character_formula _ (by linarith [not_lt.1 hlt])]
        ring
      · filter_upwards [hsn, h_k_g_snd _ (not_lt.1 hlt)] with ξ hξ h_complex_lift
        rw [hξ.2.1, (h_diff_3 _).2.2 h_complex_lift.le]
        ring
  · intro x hx
    have h_fderiv_dot := (hLog (n + 1) (C.p x) (ε ^ 2) (by positivity)).2 (cross_rel a) (inverse_in_a_prime _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 + cross_rel a (C.p x) * h (cross_rel a (C.p x))) * g x‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h_diff_3 _).1
    · intro h0
      show (1 + cross_rel a (C.p x) * h (cross_rel a (C.p x))) * g x = g x
      rw [h0]
      ring
    · intro hle
      have h1 := (h_diff_3 _).2.2 (by linarith : ε / 2 ≤ ‖cross_rel a (C.p x)‖)
      refine ⟨show (1 + cross_rel a (C.p x) * h (cross_rel a (C.p x))) * g x = 0 by rw [h1, zero_mul], ?_⟩
      funext j
      show g x * complex_holomorphic_derivative h (cross_rel a (C.p x)) 1 * conj (fderiv ℂ (cross_rel a) (C.p x) (standard_basis_vector_main_multivariable_approximation j)) = 0
      rw [moller_character_formula _ (by linarith)]
      simp
    · intro w
      show ‖prod_mk_2 (fun j => g x * complex_holomorphic_derivative h (cross_rel a (C.p x)) 1 *
        conj (fderiv ℂ (cross_rel a) (C.p x) (standard_basis_vector_main_multivariable_approximation j))) w‖ ^ 2 ≤ _
      have h_lift_preserves_pair : prod_mk_2 (fun j => g x * complex_holomorphic_derivative h (cross_rel a (C.p x)) 1 *
          conj (fderiv ℂ (cross_rel a) (C.p x) (standard_basis_vector_main_multivariable_approximation j))) w =
          g x * complex_holomorphic_derivative h (cross_rel a (C.p x)) 1 * conj (fderiv ℂ (cross_rel a) (C.p x) w) := by
        rw [continuous_linear_map_basis_expansion_holomorphic_derivative_vanishing (fderiv ℂ (cross_rel a) (C.p x)) w]
        simp only [prod_mk_2, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h_lift_preserves_pair, h_fderiv_dot.2 w, norm_mul, norm_mul, Complex.norm_conj]
      have hε2 : 0 < ε ^ 2 := by positivity
      by_cases hlt : ‖cross_rel a (C.p x)‖ < ε
      · have hd := (h_diff_3 (cross_rel a (C.p x))).2.1
        have l_pos : 0 ≤ ‖cross_rel a (C.p x)‖ := norm_nonneg _
        have hq : 0 < ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2 := by positivity
        have hL2 : ‖cross_rel a (C.p x)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ l_pos hlt.le 2
        have norm_inv_two_rat_le_one : (ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2) ^ 2 ≤ 4 * (ε ^ 2) ^ 2 :=
          calc _ ≤ (2 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hq.le (by linarith) 2
            _ = 4 * (ε ^ 2) ^ 2 := by ring
        have iterated_deriv_eq : ‖complex_holomorphic_derivative h (cross_rel a (C.p x)) 1‖ ^ 2 ≤ (c0 / ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hc : (c0 / ε ^ 2) ^ 2 ≤ 4 * c0 ^ 2 / (ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left norm_inv_two_rat_le_one (sq_nonneg c0)]
        have heq : 4 * c0 ^ 2 / ε ^ 2 * ‖g x‖ ^ 2 * (ε ^ 2 * ‖fderiv ℂ (cross_rel a) (C.p x) w‖ ^ 2 /
            (ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2) ^ 2) = ‖g x‖ ^ 2 *
            (4 * c0 ^ 2 / (ε ^ 2 + ‖cross_rel a (C.p x)‖ ^ 2) ^ 2) *
            ‖fderiv ℂ (cross_rel a) (C.p x) w‖ ^ 2 := by
          field_simp
        rw [heq, mul_pow, mul_pow]
        gcongr
        exact iterated_deriv_eq.trans hc
      · rw [moller_character_formula _ (by linarith [not_lt.1 hlt]), norm_zero, mul_zero, zero_mul,
          zero_pow two_ne_zero]
        positivity

end main_result_prop_implication_j

theorem main_result_prop_implication_j : prop_implication_j_main_implication_framework := by
  exact bounded_height_framework.height_bound_conjectures_2.main_implication_framework.main_result_prop_implication_j.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
