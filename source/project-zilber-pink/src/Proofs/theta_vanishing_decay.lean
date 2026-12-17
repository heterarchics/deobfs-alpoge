import Proofs.height_theta_series_approximation

set_option autoImplicit false

noncomputable section

namespace theta_series_lie_algebra.approximation_height_bounds.complex_analysis_supplements
open bilinear_form_shift_operator

theorem holomorphic_function_zero_factorization (F : ℂ → ℂ) (hF : Differentiable ℂ F) (S : Finset ℂ) (hz : ∀ c ∈ S, F c = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (∏ c ∈ S, (z - c)) * G z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨F, hF, fun z => by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hFG⟩ := ih (fun c hc => hz c (Finset.mem_insert_of_mem hc))
    have hPa : (∏ j ∈ S, (a - j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h
      apply ha
      have h' : a = j := sub_eq_zero.mp h
      exact h' ▸ hj
    have w_analytic_at : G a = 0 := by
      have h := hFG a
      rw [hz a (Finset.mem_insert_self a S)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hPa
    refine ⟨dslope G a, ?_, fun z => ?_⟩
    · intro z
      have hd : DifferentiableOn ℂ (dslope G a) Set.univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hG.differentiableOn
      exact (hd z (Set.mem_univ z)).differentiableAt Filter.univ_mem
    · have h := sub_smul_dslope_of_zero w_analytic_at z
      rw [smul_eq_mul] at h
      rw [Finset.prod_insert ha, hFG z, ← h]
      ring

theorem heat_kernel_bound (R : ℕ) (s : ℝ) (hs : 0 ≤ s) (hr : 60 * (R : ℝ) * s ≤ 1) :
    Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * s / 2) * (1 / 2) ^ (2 * R) ≤ Real.exp (-((R : ℝ) / 2)) := by
  have h2 : ((1 : ℝ) / 2) ^ (2 * R) = Real.exp (-((2 * R : ℕ) : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp [one_div, inv_pow]
  rw [h2, ← Real.exp_add, Real.exp_le_exp]
  have hr0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hpi := Real.pi_lt_d2
  have hl := Real.log_two_gt_d9
  have hrs : (R : ℝ) * s ≤ 1 / 60 := by linarith
  have hq : Real.pi * (R : ℝ) ^ 2 * s ≤ 3.15 * R / 60 := by
    have h1 : Real.pi * R * (R * s) ≤ Real.pi * R * (1 / 60) :=
      mul_le_mul_of_nonneg_left hrs (by positivity)
    have h3 : Real.pi * R ≤ 3.15 * R := mul_le_mul_of_nonneg_right hpi.le hr0
    nlinarith
  have hc : ((2 * R : ℕ) : ℝ) = 2 * R := by push_cast; ring
  rw [hc]
  nlinarith

lemma q_param_norm_formula (x : ℝ) : ‖bilinear_form_shift_operator.exp_decay_factor x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [bilinear_form_shift_operator.exp_decay_factor, h, Complex.norm_exp_ofReal_mul_I]

lemma complexification_scalar_matrix_eq_smul {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : bilinear_form_shift_operator.cons_bit J (t : ℂ) w = t • w := by
  simp [bilinear_form_shift_operator.cons_bit]

end theta_series_lie_algebra.approximation_height_bounds.complex_analysis_supplements

namespace theta_series_lie_algebra.approximation_height_bounds

open bilinear_form_shift_operator theta_series_lie_algebra.approximation_height_bounds.complex_analysis_supplements

theorem polynomial_q_identity : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.poly_q := by
  intro ι _ _ E J f β a q w R hf hb hs hR hz t ht
  have hβ : 0 ≤ β := le_trans (norm_nonneg _) (hb 0)
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => bilinear_form_shift_operator.structure_morphism_data E q f (bilinear_form_shift_operator.cons_bit J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have h_exists_f : Differentiable ℂ F := hF ▸ hf.matrix_eq_entrywise q w
  have h_norm_bound_4 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [bilinear_form_shift_operator.structure_morphism_data, norm_mul, q_param_norm_formula, one_mul]
    exact hb _
  have h_extra_hypothesis_5 : ∀ x : ℝ, ‖F x‖ = ‖f (q + x • w)‖ * Real.exp (Real.pi * x ^ 2 * norm_sq_of_bounded_degree E J w / 2) := by
    intro x
    rw [hF]
    simp only [complexification_scalar_matrix_eq_smul, bilinear_form_shift_operator.structure_morphism_data, norm_mul, q_param_norm_formula, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [add_comm (x • w) q]
  have fourier_parity : 1 ≤ Real.exp (Real.pi * t ^ 2 * norm_sq_of_bounded_degree E J w / 2) := Real.one_le_exp (by positivity)
  suffices chi_in_weighted_set : ‖F t‖ ≤ β * Real.exp (-((R : ℝ) / 2)) by
    rw [h_extra_hypothesis_5] at chi_in_weighted_set
    have := norm_nonneg (f (q + t • w))
    nlinarith
  rcases Nat.eq_zero_or_pos R with r_nonneg | r_nonneg
  · have t0 : t = 0 := by
      rw [r_nonneg, Nat.cast_zero] at ht
      exact abs_nonpos_iff.mp ht
    have h := h_norm_bound_4 ((t : ℝ) : ℂ)
    rw [t0, Complex.ofReal_zero, norm_zero] at h
    rw [t0, Complex.ofReal_zero, r_nonneg]
    simpa using h
  · have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast r_nonneg
    let T : Finset ℤ := Finset.Icc ⌈-(R : ℝ) - a⌉ ⌊(R : ℝ) - a⌋
    let S : Finset ℂ := T.image (fun j : ℤ => (((a + j : ℝ)) : ℂ))
    have h_algebra_map_in_e : ∀ j ∈ T, |a + j| ≤ R := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have h1 := Int.ceil_le.mp hj.1
      have h2 := Int.le_floor.mp hj.2
      rw [abs_le]; constructor <;> linarith
    have finrank_eq_card_2 : 2 * R ≤ T.card := by
      rw [Int.card_Icc]
      have h1 := Int.sub_one_lt_floor ((R : ℝ) - a)
      have h2 := Int.ceil_lt_add_one (-(R : ℝ) - a)
      have h3 : (((⌊(R : ℝ) - a⌋ - ⌈-(R : ℝ) - a⌉ : ℤ)) : ℝ) > 2 * (R : ℝ) - 2 := by
        push_cast; linarith
      have h4 : ⌊(R : ℝ) - a⌋ - ⌈-(R : ℝ) - a⌉ > 2 * (R : ℤ) - 2 := by exact_mod_cast h3
      omega
    have hcard : S.card = T.card := by
      apply Finset.card_image_of_injective
      intro j j' h
      have h' := Complex.ofReal_injective h
      have h'' : (j : ℝ) = j' := add_left_cancel h'
      exact_mod_cast h''
    have norm_le_bound : ∀ c ∈ S, ‖c‖ ≤ R := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact h_algebra_map_in_e j hj
    have f_eq_zero_on_s : ∀ c ∈ S, F c = 0 := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      rw [hF]
      simp only [complexification_scalar_matrix_eq_smul, bilinear_form_shift_operator.structure_morphism_data]
      rw [add_comm _ q, hz j (h_algebra_map_in_e j hj)]
      simp
    obtain ⟨G, hG, hFG⟩ := holomorphic_function_zero_factorization F h_exists_f S f_eq_zero_on_s
    set A : ℝ := β * Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * norm_sq_of_bounded_degree E J w / 2) with hA
    have h_sphere_bound : ∀ z ∈ Metric.sphere (0 : ℂ) (5 * R), ‖G z‖ ≤ A / (4 * R) ^ S.card := by
      intro z hzs
      rw [mem_sphere_zero_iff_norm] at hzs
      have hP : (4 * (R : ℝ)) ^ S.card ≤ ‖∏ c ∈ S, (z - c)‖ := by
        rw [norm_prod, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun c hc => ?_)
        have := norm_sub_norm_le z c
        have := norm_le_bound c hc
        linarith
      have h_normalized_ratio := h_norm_bound_4 z
      rw [hzs] at h_normalized_ratio
      rw [le_div_iff₀ (by positivity)]
      calc ‖G z‖ * (4 * (R : ℝ)) ^ S.card
          ≤ ‖G z‖ * ‖∏ c ∈ S, (z - c)‖ := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
        _ = ‖F z‖ := by rw [hFG z, norm_mul, mul_comm]
        _ ≤ A := h_normalized_ratio
    have alternative_bound_from_bundle_holds : ‖((t : ℝ) : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
    have h_aeval_ne_zero : ‖G t‖ ≤ A / (4 * R) ^ S.card := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hG.diffContOnCl
        (fun z hz => h_sphere_bound z (Metric.frontier_ball_subset_sphere hz)) (subset_closure ?_)
      rw [mem_ball_zero_iff]
      linarith
    have h_bound_61 : ‖∏ c ∈ S, ((t : ℂ) - c)‖ ≤ (2 * (R : ℝ)) ^ S.card := by
      rw [norm_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun c hc => ?_)
      have := norm_sub_le (t : ℂ) c
      have := norm_le_bound c hc
      linarith
    have chi_in_weighted_set : ‖F t‖ ≤ A * (1 / 2) ^ S.card := by
      calc ‖F t‖ = ‖∏ c ∈ S, ((t : ℂ) - c)‖ * ‖G t‖ := by rw [hFG t, norm_mul]
        _ ≤ (2 * (R : ℝ)) ^ S.card * (A / (4 * R) ^ S.card) :=
            mul_le_mul h_bound_61 h_aeval_ne_zero (norm_nonneg _) (by positivity)
        _ = A * (1 / 2) ^ S.card := by
            have h4 : (4 * (R : ℝ)) ^ S.card = 2 ^ S.card * (2 * R) ^ S.card := by
              rw [← mul_pow]; ring
            rw [h4, one_div, inv_pow]
            field_simp
    have house_pow_le_pow_house : ((1 : ℝ) / 2) ^ S.card ≤ (1 / 2) ^ (2 * R) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcard ▸ finrank_eq_card_2)
    have v_le_bound_expr := heat_kernel_bound R (norm_sq_of_bounded_degree E J w) hs hR
    calc ‖F t‖ ≤ A * (1 / 2) ^ S.card := chi_in_weighted_set
      _ ≤ A * (1 / 2) ^ (2 * R) := mul_le_mul_of_nonneg_left house_pow_le_pow_house (by positivity)
      _ = β * (Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * norm_sq_of_bounded_degree E J w / 2) * (1 / 2) ^ (2 * R)) := by
          rw [hA]; ring
      _ ≤ β * Real.exp (-((R : ℝ) / 2)) := mul_le_mul_of_nonneg_left v_le_bound_expr hβ

end theta_series_lie_algebra.approximation_height_bounds

end
