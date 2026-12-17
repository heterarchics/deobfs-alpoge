import Mathlib
import Proofs.dirichlet_kernel_approx

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

open Complex Set Filter Topology Metric

theorem periodic_function_bound_first_instance : elliptic_torsion_conjecture.weierstrass_period_bounds.A.periodic_function_bound_weierstrass_function_properties := by
  intro φ Y M ε n hodd h_sep_4 hε hd hper hM extended_node_to_base t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h_sep_4
  have omega1_relation : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have h_closure_eq_2 : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← h_closure_eq_2]; exact subset_closure
  have hq_exists : Differentiable ℂ (periodic_function_approximation φ p n) := by unfold periodic_function_approximation dirichlet_kernel_sum; fun_prop
  have theorem_aux : Differentiable ℂ (complex_sine_pi_n_t n) := fun z => (sin_pi_n_has_deriv n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - periodic_function_approximation φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub hq_exists.differentiableOn
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [h_closure_eq_2, hg]; exact hd.continuousOn.sub hq_exists.continuous.continuousOn
  have h_periodic_shift : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [phi_function_periodicity, hper w hw]
  have h_sin_root_implies : ∀ z, complex_sine_pi_n_t n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (periodic_interp_agrees_at_roots φ hp hY.le hper hz).1
  have h_mem_u : ∀ z, complex_sine_pi_n_t n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (periodic_interp_agrees_at_roots φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, complex_sine_pi_n_t n z = 0 → g z = 0 ∧ deriv (complex_sine_pi_n_t n) z ≠ 0 :=
    fun z _ hz => ⟨h_sin_root_implies z hz, sin_pi_n_zeros_are_simple hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → complex_sine_pi_n_t n z ≠ 0 :=
    fun z _ hz h0 => hz (h_mem_u z h0)
  have h_irred_poly := quotient_diff_cont_on_cl hUo hgd theorem_aux alg_elem_in_bot_over_alg_closed house_zero_eq_zero_house_function_and_theta_polynomials hout
  have hcont : ContinuousOn (isomorphic_extension_criterion g (complex_sine_pi_n_t n)) {t : ℂ | |t.im| ≤ Y} := h_closure_eq_2 ▸ h_irred_poly.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → isomorphic_extension_criterion g (complex_sine_pi_n_t n) (u + 1) = - isomorphic_extension_criterion g (complex_sine_pi_n_t n) u := by
    intro u hu
    by_cases hs0 : complex_sine_pi_n_t n u = 0
    · have h_u_exists_3 := h_mem_u u hs0
      have hs1 : complex_sine_pi_n_t n (u + 1) = 0 := by rw [periodicity_sign_shift hp, hs0, neg_zero]
      rw [quotient_zero_case hs1, quotient_zero_case hs0]
      have main_theorem_assembly_3 : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds h_u_exists_3] with x hx
        exact h_periodic_shift x (hUS hx)
      rw [main_theorem_assembly_3, odd_n_deriv_anti_periodicity hp, div_neg]
    · have hs1 : complex_sine_pi_n_t n (u + 1) ≠ 0 := by rw [periodicity_sign_shift hp]; exact neg_ne_zero.2 hs0
      rw [quotient_nonzero_case hs1, quotient_nonzero_case hs0,           h_periodic_shift u hu, periodicity_sign_shift hp, div_neg]
  have h_quotient_periodic : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖isomorphic_extension_criterion g (complex_sine_pi_n_t n) (u + m)‖ = ‖isomorphic_extension_criterion g (complex_sine_pi_n_t n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨alg_closure, log_approx_bound⟩ : ∃ alg_closure : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖isomorphic_extension_criterion g (complex_sine_pi_n_t n) z‖ ≤ alg_closure := by
    have strip_subset_slab : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have h_is_compact : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + Y)).subset ?_
      intro z hz
      simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz.1.2⟩
      have h2 : |z.im| ≤ Y := abs_le.2 hz.2
      linarith
    exact h_is_compact.exists_bound_of_continuousOn (hcont.mono strip_subset_slab)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖isomorphic_extension_criterion g (complex_sine_pi_n_t n) z‖ ≤ alg_closure := by
    intro z hz
    have norm_nonneg_z : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have h_im_bound_3 : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, h_quotient_periodic m _ h_im_bound_3]; exact log_approx_bound _ norm_nonneg_z
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← h_quotient_periodic m z hz, ← this]; exact log_approx_bound _ norm_nonneg_z
  have h_approx_cond_2 : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have imag_part_bound : ∀ z : ℂ, |z.im| = Y →
      ‖isomorphic_extension_criterion g (complex_sine_pi_n_t n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have ideal_restriction_norm_bound := sinh_lower_bound_complex_sine_norm n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos h_approx_cond_2]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos h_approx_cond_2]
    rw [habs] at ideal_restriction_norm_bound
    have hs0 : complex_sine_pi_n_t n z ≠ 0 := by intro h0; rw [h0, norm_zero] at ideal_restriction_norm_bound; linarith
    rw [quotient_nonzero_case hs0, norm_div]
    have h_cond : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (periodic_function_approximation φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := norm_bound_interp_with_small_values φ hp extended_node_to_base z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) h_cond
    rw [div_le_div_iff₀ (by linarith) h_approx_cond_2]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left ideal_restriction_norm_bound hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖isomorphic_extension_criterion g (complex_sine_pi_n_t n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) h_irred_poly ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound alg_closure ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact imag_part_bound w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact imag_part_bound w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans h_sep_4
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have h_divisibility_7 : φ t = periodic_function_approximation φ p n t + complex_sine_pi_n_t n t * isomorphic_extension_criterion g (complex_sine_pi_n_t n) t := by
    rw [quotient_times_denominator (h_sin_root_implies t), hg]; ring
  have h_matrix_eq_5 : ‖periodic_function_approximation φ p n t‖ ≤ 24 * n * ε := by
    refine (norm_bound_interp_with_small_values φ hp extended_node_to_base t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := exp_pi_lt_23_5
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖complex_sine_pi_n_t n t‖ ≤ 12 := by
    refine (complex_sine_norm_upper_bound_cosh n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) cosh_pi_le_12)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have h_approx_bound_13 := hPL t htS
  rw [h_divisibility_7]
  calc ‖periodic_function_approximation φ p n t + complex_sine_pi_n_t n t * isomorphic_extension_criterion g (complex_sine_pi_n_t n) t‖
      ≤ ‖periodic_function_approximation φ p n t‖ + ‖complex_sine_pi_n_t n t‖ * ‖isomorphic_extension_criterion g (complex_sine_pi_n_t n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add h_matrix_eq_5 (mul_le_mul hst h_approx_bound_13 (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem periodic_function_bound_second_instance : elliptic_torsion_conjecture.weierstrass_period_bounds.A.periodic_function_bound_weierstrass_function_properties := elliptic_torsion_conjecture.weierstrass_period_bounds.dirichlet_kernel_approximation.periodic_function_bound_first_instance

end elliptic_torsion_conjecture.weierstrass_period_bounds
