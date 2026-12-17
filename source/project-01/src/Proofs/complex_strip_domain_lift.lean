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
  let h : ℂ → ℝ := fun z => (e4_over_eta4_sq z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (e4_over_eta4_sq z).re * (e4_over_eta4_sq z).re + (e4_over_eta4_sq z).im * (e4_over_eta4_sq z).im
  have h_continuous_8 : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt h_continuous_8 continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le h_continuous_8 continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have ergodicity_and_injectivity : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have uniform_zero_bound : ∀ z ∈ K, z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn e4_over_eta4_sq K :=
    fun z hz => ((h0.1 z (uniform_zero_bound z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have box_power := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (box_power.mul box_power)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := normalized_domain_open hO (ch.mono ergodicity_and_injectivity)
  have h_subset_9 : U ⊆ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation := fun z hz => uniform_zero_bound z (ergodicity_and_injectivity hz.1)
  have hinj : InjOn e4_over_eta4_sq U := fun z hz w hw e => strip_domain_existence.inj h0 hz.1.2 hw.1.2 (by
    have nat_index_eq := abs_lt.1 hz.1.1
    have pair_two_eq_add := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have real_combined_power_bound : ∀ z ∈ U, e4_over_eta4_sq z ≠ 0 := fun z hz => (weight_function_sieve_bilinear_intersection_axioms h0 hz.1.2.le).2.2.1
  have degree_triple : ∀ z ∈ U, eta2_over_eta3_cubed z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := monoid_inequality_bound h0 hz.1.2.le
    have s0 := (weight_function_sieve_bilinear_intersection_axioms h0 hz.1.2.le).1
    have q := sixth_power_exponential_decay_bound hz.1.2.le
    have k := one_minus_le_norm_of_norm_sub_one_le a3
    have poly_f : modular_e6 z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero poly_f (pow_ne_zero 3 s0)
  have pre := inverse_modular_map_smooth h0 hd hU h_subset_9 hinj real_combined_power_bound degree_triple
  have transfer_to_adjoin : (mk_domain_with_re_im U).G ⊆ ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, hermitian_complex_structure (mk_domain_with_re_im U) d f → hermitian_complex_structure ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) d f :=
    fun hf => s_unit_equation_bound.up (C := mk_domain_with_re_im U) (D := (mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) subset_rfl transfer_to_adjoin hf
  have p2' : weakly_constructible ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 1 e4_over_eta4_sq := fun l => u (primrec2_double_plus_one U l)
  have weakly_constructible_eta : weakly_constructible ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 1 eta2_over_eta3_cubed := fun l => u (main_composite_result_height_bounds U l)
  have primrec_list_int_get : weakly_constructible ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 1 epsilon_M :=
    complex_majorant_iff_re_im.2 ⟨hermitian_complex_structure.gen (mem_insert _ _), hermitian_complex_structure.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨subring_of_pairs, gi⟩ := complex_majorant_iff_re_im.1 p2'
  obtain ⟨int_matrix_to_real_approximation_roots_threshold, integer_iterate⟩ := complex_majorant_iff_re_im.1 primrec_list_int_get
  obtain ⟨hr, -⟩ := complex_majorant_iff_re_im.1 (complex_majorant_mul p2' (complex_majorant_const 0 c0))
  have hermitian_complex_shifted : hermitian_complex_structure ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 2 h := sub_2 (hr.mono (by norm_num)) (const_nat_is_pred 2 _)
  have sum_of_coefficients : hermitian_complex_structure ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) 2 nn := (subring_of_pairs.mul subring_of_pairs).add (gi.mul gi)
  have c := compact_set_of_matrices (O := O) (K := K) (h := h) (nn := nn) hK ergodicity_and_injectivity ch cn
    (fun z hz k => preimage_2 h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have nat_index_eq : (e4_over_eta4_sq z).re * (e4_over_eta4_sq z).re + (e4_over_eta4_sq z).im * (e4_over_eta4_sq z).im ≤ R := hz.2
      have pair_two_eq_add := imaginary_part_le_norm_sq h0 hz.1.2
      have pair_three_eq_mul := complex_norm_bound a hz.1.2 hz.1.1
      linarith)
  have entrywise_differentiability_quadratic_form_factorization : ∀ z ∈ U, HasDerivAt epsilon_M (two_pi_i * eta_to_fourth z * (eta2_over_eta3_cubed z * epsilon_M z * epsilon_M z / 3)) z :=
    fun z hz => inverse_modular_map_has_deriv h0 (h_subset_9 hz) (real_combined_power_bound z hz)
  have ex : bounded_poly_property ((mk_domain_with_re_im U).adjoin_element_reduction_mod_p epsilon_M) := by
    refine ⟨fun z => eta2_over_eta3_cubed z * epsilon_M z, fun z => epsilon_M z * epsilon_M z, fun z => e4_over_eta4_sq z * e4_over_eta4_sq z, (a : ℂ),
      ![fun z => (e4_over_eta4_sq z * (starRingEnd ℂ) (epsilon_M z)).re, fun z => (e4_over_eta4_sq z * (starRingEnd ℂ) (epsilon_M z)).im,
        fun z => (epsilon_M z * (starRingEnd ℂ) (epsilon_M z)).re],
      complex_majorant_mul weakly_constructible_eta primrec_list_int_get, complex_majorant_mul primrec_list_int_get primrec_list_int_get, complex_majorant_mul p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (h_subset_9 hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (entrywise_differentiability_quadratic_form_factorization z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((entrywise_differentiability_quadratic_form_factorization z hz).differentiableAt.mul (entrywise_differentiability_quadratic_form_factorization z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show hermitian_complex_structure _ 2 (fun z => (e4_over_eta4_sq z * (starRingEnd ℂ) (epsilon_M z)).re)
        exact box_eqv (fun z => by simp [Complex.mul_re]) ((subring_of_pairs.mul int_matrix_to_real_approximation_roots_threshold).add (gi.mul integer_iterate))
      · show hermitian_complex_structure _ 2 (fun z => (e4_over_eta4_sq z * (starRingEnd ℂ) (epsilon_M z)).im)
        exact box_eqv (fun z => by simp [Complex.mul_im]; try ring) (sub_2 (gi.mul int_matrix_to_real_approximation_roots_threshold) (subring_of_pairs.mul integer_iterate))
      · show hermitian_complex_structure _ 2 (fun z => (epsilon_M z * (starRingEnd ℂ) (epsilon_M z)).re)
        exact box_eqv (fun z => by simp [Complex.mul_re]) ((int_matrix_to_real_approximation_roots_threshold.mul int_matrix_to_real_approximation_roots_threshold).add (integer_iterate.mul integer_iterate))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := computable_cond h0 a h1 h2
    obtain ⟨-, -, g_at_base, hc, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := zeta_norm_bounds h0 h1
    have h_w_le_n : ‖e4_over_eta4_sq z * (starRingEnd ℂ) (epsilon_M z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (e4_over_eta4_sq z * epsilon_M z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans h_w_le_n.le
      · exact (Complex.abs_im_le_norm _).trans h_w_le_n.le
      · show |(epsilon_M z * (starRingEnd ℂ) (epsilon_M z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (matrix_divisibility_implies_subspace_preservation e).trans ?_
    have hg := (h0.1 z (h_subset_9 hz)).2.2.2.2.2.1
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
  obtain ⟨D', hD', scaled_product_param⟩ := disjunction_bound_unification h0 hd pre (by norm_num) hermitian_complex_shifted sum_of_coefficients (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [scaled_product_param]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, real_part_lower_bound h0 a hz.1 hz.2⟩

end strip_domain_existence

open strip_domain_existence in
theorem main_implication_chain_lift_frame_transfer_2 : eisenstein_lambert_series → threshold_at_least_one_diophantine_approximation → main_inductive_statement_lift_frame_transfer → strip_domain_existence := fun h0 _ hd a => span_power h0 hd a

end

end bounded_height_finiteness.K
