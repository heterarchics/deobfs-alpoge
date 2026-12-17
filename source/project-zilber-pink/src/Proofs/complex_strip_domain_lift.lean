import Mathlib
import Proofs.valuation_exp_bounds_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem span_power (h0 : eisenstein_lambert_series) (hd : main_inductive_statement_lift_frame_transfer) (a : ℝ) :
    ∃ D, domain_conditions D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (two_pi_i * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (pair_with_shift z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (pair_with_shift z).re * (pair_with_shift z).re + (pair_with_shift z).im * (pair_with_shift z).im
  have h_continuous_5 : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt h_continuous_5 continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le h_continuous_5 continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have frame_weight_bounds_and_trilinear_estimates : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have uniform_zero_bound : ∀ z ∈ K, z ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn pair_with_shift K :=
    fun z hz => ((h0.1 z (uniform_zero_bound z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have bound_iterated := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (bound_iterated.mul bound_iterated)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := cocycle_ray_open hO (ch.mono frame_weight_bounds_and_trilinear_estimates)
  have h_subset_8 : U ⊆ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := fun z hz => uniform_zero_bound z (frame_weight_bounds_and_trilinear_estimates hz.1)
  have hinj : InjOn pair_with_shift U := fun z hz w hw e => strip_domain_existence.inj h0 hz.1.2 hw.1.2 (by
    have matrix_right_inverse := abs_lt.1 hz.1.1
    have matrix_left_inverse := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have shift_two : ∀ z ∈ U, pair_with_shift z ≠ 0 := fun z hz => (weight_function_sieve_bilinear_intersection_axioms h0 hz.1.2.le).2.2.1
  have degree_triple : ∀ z ∈ U, eta2_over_eta3_cubed z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := modular_form_norm_estimates h0 hz.1.2.le
    have s0 := (weight_function_sieve_bilinear_intersection_axioms h0 hz.1.2.le).1
    have q := sixth_power_exponential_decay_bound hz.1.2.le
    have k := one_minus_le_norm_of_norm_sub_one_le a3
    have height_zero_real : modular_e6 z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero height_zero_real (pow_ne_zero 3 s0)
  have pre := inverse_modular_map_smooth h0 hd hU h_subset_8 hinj shift_two degree_triple
  have product_property_transfer : (mk_domain_with_re_im U).G ⊆ ((mk_domain_with_re_im U).val_adjugate epsilon_M).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, hermitian_complex_structure (mk_domain_with_re_im U) d f → hermitian_complex_structure ((mk_domain_with_re_im U).val_adjugate epsilon_M) d f :=
    fun hf => s_unit_equation_bound.up (C := mk_domain_with_re_im U) (D := (mk_domain_with_re_im U).val_adjugate epsilon_M) subset_rfl product_property_transfer hf
  have p2' : weakly_constructible ((mk_domain_with_re_im U).val_adjugate epsilon_M) 1 pair_with_shift := fun l => u (p_ne_two_jet_integral_uniqueness U l)
  have weakly_constructible_eta : weakly_constructible ((mk_domain_with_re_im U).val_adjugate epsilon_M) 1 eta2_over_eta3_cubed := fun l => u (two_pow_le_ack_three U l)
  have smul_zero_is_zero : weakly_constructible ((mk_domain_with_re_im U).val_adjugate epsilon_M) 1 epsilon_M :=
    complex_majorant_iff_re_im.2 ⟨hermitian_complex_structure.gen (mem_insert _ _), hermitian_complex_structure.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨to_onnf_abbrev, gi⟩ := complex_majorant_iff_re_im.1 p2'
  obtain ⟨int_to_real_matrix_map, gamma_in_level3_implies⟩ := complex_majorant_iff_re_im.1 smul_zero_is_zero
  obtain ⟨hr, -⟩ := complex_majorant_iff_re_im.1 (complex_majorant_mul p2' (complex_majorant_const 0 c0))
  have hermitian_complex_shifted : hermitian_complex_structure ((mk_domain_with_re_im U).val_adjugate epsilon_M) 2 h := sub_2 (hr.mono (by norm_num)) (ring_hom_agreement_on_vanishing_elements 2 _)
  have sum_of_coefficients : hermitian_complex_structure ((mk_domain_with_re_im U).val_adjugate epsilon_M) 2 nn := (to_onnf_abbrev.mul to_onnf_abbrev).add (gi.mul gi)
  have c := annihilator_is_zero (O := O) (K := K) (h := h) (nn := nn) hK frame_weight_bounds_and_trilinear_estimates ch cn
    (fun z hz k => bound_witness h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have matrix_right_inverse : (pair_with_shift z).re * (pair_with_shift z).re + (pair_with_shift z).im * (pair_with_shift z).im ≤ R := hz.2
      have matrix_left_inverse := imaginary_part_le_norm_sq h0 hz.1.2
      have unit_shift_lemma := complex_norm_bound a hz.1.2 hz.1.1
      linarith)
  have entrywise_differentiability_quadratic_form_factorization : ∀ z ∈ U, HasDerivAt epsilon_M (two_pi_i * eta_to_fourth z * (eta2_over_eta3_cubed z * epsilon_M z * epsilon_M z / 3)) z :=
    fun z hz => inverse_modular_map_has_deriv h0 (h_subset_8 hz) (shift_two z hz)
  have ex : root_system_parameters ((mk_domain_with_re_im U).val_adjugate epsilon_M) := by
    refine ⟨fun z => eta2_over_eta3_cubed z * epsilon_M z, fun z => epsilon_M z * epsilon_M z, fun z => pair_with_shift z * pair_with_shift z, (a : ℂ),
      ![fun z => (pair_with_shift z * (starRingEnd ℂ) (epsilon_M z)).re, fun z => (pair_with_shift z * (starRingEnd ℂ) (epsilon_M z)).im,
        fun z => (epsilon_M z * (starRingEnd ℂ) (epsilon_M z)).re],
      complex_majorant_mul weakly_constructible_eta smul_zero_is_zero, complex_majorant_mul smul_zero_is_zero smul_zero_is_zero, complex_majorant_mul p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (h_subset_8 hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (entrywise_differentiability_quadratic_form_factorization z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((entrywise_differentiability_quadratic_form_factorization z hz).differentiableAt.mul (entrywise_differentiability_quadratic_form_factorization z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show hermitian_complex_structure _ 2 (fun z => (pair_with_shift z * (starRingEnd ℂ) (epsilon_M z)).re)
        exact box_eqv (fun z => by simp [Complex.mul_re]) ((to_onnf_abbrev.mul int_to_real_matrix_map).add (gi.mul gamma_in_level3_implies))
      · show hermitian_complex_structure _ 2 (fun z => (pair_with_shift z * (starRingEnd ℂ) (epsilon_M z)).im)
        exact box_eqv (fun z => by simp [Complex.mul_im]; try ring) (sub_2 (gi.mul int_to_real_matrix_map) (to_onnf_abbrev.mul gamma_in_level3_implies))
      · show hermitian_complex_structure _ 2 (fun z => (epsilon_M z * (starRingEnd ℂ) (epsilon_M z)).re)
        exact box_eqv (fun z => by simp [Complex.mul_re]) ((int_to_real_matrix_map.mul int_to_real_matrix_map).add (gamma_in_level3_implies.mul gamma_in_level3_implies))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, abs_le_one_cases⟩ := computable_cond h0 a h1 h2
    obtain ⟨-, -, g_at_base, hc, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := zeta_norm_bounds h0 h1
    have h_w_le_n : ‖pair_with_shift z * (starRingEnd ℂ) (epsilon_M z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (pair_with_shift z * epsilon_M z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans h_w_le_n.le
      · exact (Complex.abs_im_le_norm _).trans h_w_le_n.le
      · show |(epsilon_M z * (starRingEnd ℂ) (epsilon_M z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (abs_le_one_cases e).trans ?_
    have hg := (h0.1 z (h_subset_8 hz)).2.2.2.2.2.1
    have hzt : HasDerivAt epsilon_M (-((two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3)) * epsilon_M z ^ 2)) z :=
      (entrywise_differentiability_quadratic_form_factorization z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [fderiv_re_product_conjugate hg hzt, fderiv_im_product_conjugate hg hzt, fderiv_re_product_conjugate hzt hzt, real_part_identity]
    have mul_W_is_zero := imag_part_lower_bound (d := two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3)) (e := e) hc
    have k : |-2 * ‖epsilon_M z‖ ^ 2 * (two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3) * e * epsilon_M z).re| =
        2 * ‖epsilon_M z‖ ^ 2 * |(two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3) * e * epsilon_M z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖epsilon_M z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', def_adjoint_commutator⟩ := loc_product_form_transfer h0 hd pre (by norm_num) hermitian_complex_shifted sum_of_coefficients (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [def_adjoint_commutator]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, real_part_lower_bound h0 a hz.1 hz.2⟩

end strip_domain_existence

open strip_domain_existence in
theorem main_implication_chain_lift_frame_transfer_2 : eisenstein_lambert_series → adjoin_range_T → main_inductive_statement_lift_frame_transfer → strip_domain_existence := fun h0 _ hd a => span_power h0 hd a

end

end bounded_height_finiteness.K
