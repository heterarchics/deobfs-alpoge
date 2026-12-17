import Mathlib
import Proofs.taylor_approximation_shift
import Proofs.complex_test_function

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.test_function_smoothness

open Metric Set Module smoothness_algebra cont_diff_preservation bounded_function_algebra approximation_transfer_2

theorem tanh_properties (t : ℝ) : real_part t ^ 2 < 1 ∧ t = real_part t * (1 - real_part t * real_part t)⁻¹ ∧
    HasDerivAt real_part ((1 - real_part t * real_part t) * (1 - real_part t * real_part t) * (1 + real_part t * real_part t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have homogeneous_poly_deriv_at_zero := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold real_part
  refine ⟨?_, ?_, homogeneous_poly_deriv_at_zero.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem coth_properties (u : ℝ) : 0 < imag_part u ∧ u = imag_part u + (-1) * (imag_part u)⁻¹ ∧
    HasDerivAt imag_part (imag_part u * imag_part u * (1 + imag_part u * imag_part u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have homogeneous_poly_deriv_at_zero := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold imag_part
  refine ⟨?_, ?_, homogeneous_poly_deriv_at_zero.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem map_re_equals_tanh (t u : ℝ) : (complex_test_function t u).re = real_part t := by simp [complex_test_function]
theorem map_im_equals_three_fourths_plus_coth (t u : ℝ) : (complex_test_function t u).im = 3 / 4 + imag_part u := by simp [complex_test_function]

theorem map_range_bounds (t u : ℝ) : |(complex_test_function t u).re| < 1 ∧ 3 / 4 < (complex_test_function t u).im := by
  rw [map_re_equals_tanh, map_im_equals_three_fourths_plus_coth]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (tanh_properties t).1, by linarith [(coth_properties u).1]⟩

theorem map_smooth (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => complex_test_function p.1 p.2) := by
  have h1 : ContDiff ℝ k real_part := by
    unfold real_part
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k imag_part := by
    unfold imag_part
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold complex_test_function
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem map_range_characterization_test_function_smoothness : range (fun p : ℝ × ℝ => complex_test_function p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact map_range_bounds _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (complex_test_function _ _).re = _
    rw [map_re_equals_tanh, real_part, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (complex_test_function _ _).im = _
    rw [map_im_equals_three_fourths_plus_coth, imag_part]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def symplectic_orbit_axioms_bundle : List (ℂ → ℂ) := [id, eisenstein_e2, modular_e4, modular_e6, fun z => (discriminant_of_z z)⁻¹]
noncomputable def one_plus_re_sq_inv (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def ad_B_E_L_identity (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def algebraic_group_decomposition : List (ℂ → ℝ) :=
  one_plus_re_sq_inv :: ad_B_E_L_identity :: (symplectic_orbit_axioms_bundle.map (fun f z => (f z).re) ++ symplectic_orbit_axioms_bundle.map (fun f z => (f z).im))

theorem mem_test_function_list_iff {h : ℂ → ℝ} : h ∈ algebraic_group_decomposition ↔ h = one_plus_re_sq_inv ∨ h = ad_B_E_L_identity ∨ (∃ f ∈ symplectic_orbit_axioms_bundle, (fun z => (f z).re) = h) ∨
    ∃ f ∈ symplectic_orbit_axioms_bundle, (fun z => (f z).im) = h := by
  simp only [algebraic_group_decomposition, List.mem_cons, List.mem_append, List.mem_map]

theorem mem_core_function_list_iff {f : ℂ → ℂ} : f ∈ symplectic_orbit_axioms_bundle ↔ f = id ∨ f = eisenstein_e2 ∨ f = modular_e4 ∨ f = modular_e6 ∨ f = fun z => (discriminant_of_z z)⁻¹ := by
  simp only [symplectic_orbit_axioms_bundle, List.mem_cons, List.not_mem_nil, or_false]

theorem upper_half_plane_is_open_abc_covering_taylor : IsOpen abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const Complex.continuous_im

theorem has_deriv_at_inverse (ring_int_embedding : eisenstein_lambert_series) {z : ℂ} (hz : z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) :
    HasDerivAt (fun z => (discriminant_of_z z)⁻¹) (-two_pi_i * (eisenstein_e2 z * (discriminant_of_z z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := ring_int_embedding.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (upper_half_plane_is_open_abc_covering_taylor.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, threshold_count]; push_cast; field_simp
  · show (discriminant_of_z w)⁻¹ = (eta_to_fourth w ^ 6)⁻¹
    rw [(ring_int_embedding.1 w hw).2.1]

theorem core_functions_cont_diff (ring_int_embedding : eisenstein_lambert_series) {f : ℂ → ℂ} (hf : f ∈ symplectic_orbit_axioms_bundle) (k : ℕ) : ContDiffOn ℝ k f abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  have : DifferentiableOn ℂ f abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := ring_int_embedding.1 z hz
    rcases mem_core_function_list_iff.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (has_deriv_at_inverse ring_int_embedding hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn upper_half_plane_is_open_abc_covering_taylor).restrict_scalars ℝ

theorem test_functions_cont_diff (ring_int_embedding : eisenstein_lambert_series) {h : ℂ → ℝ} (hh : h ∈ algebraic_group_decomposition) (k : ℕ) : ContDiffOn ℝ k h abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases mem_test_function_list_iff.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (core_functions_cont_diff ring_int_embedding hf k)
  · exact c2.comp_contDiffOn (core_functions_cont_diff ring_int_embedding hf k)

def D_one_le_D : matrix_inverse_data ℂ := ⟨abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, {h | h ∈ algebraic_group_decomposition}⟩

theorem core_functions_smooth_order_1 {f : ℂ → ℂ} (hf : f ∈ symplectic_orbit_axioms_bundle) : weakly_constructible D_one_le_D 1 f :=
  (complex_degree_iff_real_imag_parts _ _).2 ⟨.gen (mem_test_function_list_iff.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (mem_test_function_list_iff.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem sandwich_mul_distrib {d e : ℕ} {f g : ℂ → ℂ} (hf : weakly_constructible D_one_le_D d f) (hg : weakly_constructible D_one_le_D e g) :
    weakly_constructible D_one_le_D (d + e) (fun z => f z * g z) := (threshold_at_least_one_lift_frame_transfer ℂ D_one_le_D).2.2.2.2.2.2 d e f g hf hg

theorem ad_equiv_matrix_scalar_extension {f g h : ℂ → ℂ} (hf : weakly_constructible D_one_le_D 2 f) (hg : weakly_constructible D_one_le_D 2 g) (a b : ℂ)
    (e : ∀ z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical, h z = a * f z + b * g z) : weakly_constructible D_one_le_D 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (sandwich_mul_distrib (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (sandwich_mul_distrib (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem fderiv_core_function_smooth_order_3 (ring_int_embedding : eisenstein_lambert_series) {f : ℂ → ℂ} (hf : f ∈ symplectic_orbit_axioms_bundle) (e : ℂ) : weakly_constructible D_one_le_D 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inr (Or.inl rfl)))
  have Q := core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases mem_core_function_list_iff.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact ad_equiv_matrix_scalar_extension (sandwich_mul_distrib P P) (vector_smoothness_degree_monotone Q (by omega)) (e * two_pi_i / 12) (-(e * two_pi_i / 12)) fun z hz => by
      rw [fd (ring_int_embedding.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact ad_equiv_matrix_scalar_extension (sandwich_mul_distrib P Q) (vector_smoothness_degree_monotone R (by omega)) (e * two_pi_i / 3) (-(e * two_pi_i / 3)) fun z hz => by
      rw [fd (ring_int_embedding.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact ad_equiv_matrix_scalar_extension (sandwich_mul_distrib P R) (sandwich_mul_distrib Q Q) (e * two_pi_i / 2) (-(e * two_pi_i / 2)) fun z hz => by
      rw [fd (ring_int_embedding.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact ad_equiv_matrix_scalar_extension (sandwich_mul_distrib P I) (sandwich_mul_distrib P I) (-(e * two_pi_i)) 0 fun z hz => by rw [fd (has_deriv_at_inverse ring_int_embedding hz)]; ring

theorem pre : hermitian_complex_structure D_one_le_D 1 (fun z => z.re) := ((complex_degree_iff_real_imag_parts _ _).1 (core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inl rfl)))).1
theorem shifted_im_is_order_1_smooth : hermitian_complex_structure D_one_le_D 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((complex_degree_iff_real_imag_parts _ _).1 (core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem is_order_1_smooth : hermitian_complex_structure D_one_le_D 1 one_plus_re_sq_inv := .gen (mem_test_function_list_iff.2 (Or.inl rfl))
theorem inverse_shifted_imag_sq_is_order_1_smooth : hermitian_complex_structure D_one_le_D 1 ad_B_E_L_identity := .gen (mem_test_function_list_iff.2 (Or.inr (Or.inl rfl)))

theorem fderiv_third_order_bound (ring_int_embedding : eisenstein_lambert_series) {h : ℂ → ℝ} (hh : h ∈ algebraic_group_decomposition) (e : ℂ) : hermitian_complex_structure D_one_le_D 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have kernel_nonzero : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv kernel_nonzero).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ symplectic_orbit_axioms_bundle, ∀ l : ℂ →L[ℝ] ℝ, hermitian_complex_structure D_one_le_D 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((core_functions_cont_diff ring_int_embedding hf 1).differentiableOn (by simp)).differentiableAt
        (upper_half_plane_is_open_abc_covering_taylor.mem_nhds hz)).hasFDerivAt).fderiv _) (fderiv_core_function_smooth_order_3 ring_int_embedding hf e l)
  rcases mem_test_function_list_iff.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (bounded_scalar_mult_bounded_function_algebra (.mul (.mul pre is_order_1_smooth) is_order_1_smooth) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (bounded_scalar_mult_bounded_function_algebra (.mul (.mul shifted_im_is_order_1_smooth inverse_shifted_imag_sq_is_order_1_smooth) inverse_shifted_imag_sq_is_order_1_smooth) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem fourth_order_smoothness (ring_int_embedding : eisenstein_lambert_series) : weakly_constructible D_one_le_D 4 abc_analytic_foundation.upper_half_part := by
  have Q := core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (sandwich_mul_distrib (sandwich_mul_distrib (sandwich_mul_distrib Q Q) Q) I l)
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q, -⟩ := ring_int_embedding.1 z hz
  rw [a_le_t_minus_invR_times_J_with_Q, ← a2, pair_with_shift]; field_simp

end bounded_height_finiteness.K.test_function_smoothness
