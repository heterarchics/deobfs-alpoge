import Proofs.analytic_separate_diff

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
open Complex Filter Topology Metric
open matrix_quadratic_form_bounds (ex)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {f H H' : E → ℂ}
theorem height_inv_real_le_two (x v : E) : Tendsto (fun t : ℂ => x + t • v) (𝓝 0) (𝓝 x) :=
  Continuous.tendsto' (by fun_prop) _ _ (by simp)
theorem analytic_at_composition_line {x v : E} {t : ℂ} (h : AnalyticAt ℂ f (x + t • v)) : AnalyticAt ℂ (fun t : ℂ => f (x + t • v)) t :=
  AnalyticAt.comp (f := fun t : ℂ => x + t • v) h (by fun_prop)
variable [FiniteDimensional ℂ E]
theorem differentiable_implies_analytic_opaque (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0) : AnalyticOnNhd ℂ f U := fun a ha => by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨r, hr, s⟩ := Metric.isOpen_iff.1 (hU.preimage e.symm.continuous) (e a) (by simpa)
  have := automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic_at_from_scalar_separate_diff (f := f ∘ e.symm) hr (hc.comp e.symm.continuous.continuousOn s) fun x hx i t ht => by
    have h := hd _ (s (automorphic_forms_lie_algebra.analyticity_from_differentiability.product_update_split hx ht)) (e.symm (Pi.single i 1))
    rw [show (fun t' => (f ∘ e.symm) (Function.update x i t')) = (fun s : ℂ => f (e.symm (Function.update x i t) +
      s • e.symm (Pi.single i 1))) ∘ fun t' => t' - t from funext fun t' => congrArg f (by
        rw [← map_smul, ← map_add]; congr 1; ext j; by_cases c : j = i <;> simp [c])]
    exact (DifferentiableAt.comp t (by simpa only [id, sub_self] using h) (differentiableAt_id.sub_const t)).differentiableWithinAt
  simpa [Function.comp_def] using this.comp (e.analyticAt a)
theorem analytic_patching (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hc : ContinuousOn H U) (h1 : ∀ x ∈ U, f x ≠ 0 → AnalyticAt ℂ H x)
    (h2 : AnalyticOnNhd ℂ H' U) (h3 : ∀ x ∈ U, f x = 0 → H x = H' x) : AnalyticOnNhd ℂ H U := differentiable_implies_analytic_opaque hU hc fun x hx v => by
  have m : ∀ᶠ t : ℂ in 𝓝 0, x + t • v ∈ U := height_inv_real_le_two x v (hU.mem_nhds hx)
  rcases (analytic_at_composition_line (hf _ m.self_of_nhds)).eventually_eq_zero_or_eventually_ne_zero with c | c
  · exact (analytic_at_composition_line (h2 _ m.self_of_nhds)).differentiableAt.congr_of_eventuallyEq ((m.and c).mono fun t h => h3 _ h.1 h.2)
  · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (((m.filter_mono nhdsWithin_le_nhds).and c).mono
      fun t h => (analytic_at_composition_line (h1 _ h.1 h.2)).differentiableAt) (ContinuousAt.comp (f := fun t : ℂ => x + t • v)
        (hc.continuousAt (hU.mem_nhds m.self_of_nhds)) (by fun_prop))).differentiableAt
theorem analytic_division_by_linear_form (hU : IsOpen U) (l : E →L[ℂ] ℂ) {e : E} (he : l e = 1) (hH : AnalyticOnNhd ℂ H U)
    (h0 : ∀ x ∈ U, l x = 0 → H x = 0) : ∃ H₁, AnalyticOnNhd ℂ H₁ U ∧ ∀ x ∈ U, H x = l x * H₁ x := by
  classical
  have a1 : AnalyticOnNhd ℂ (fun x => fderiv ℂ H x e) U := fun x hx =>
    ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp (hH.fderiv x hx)
  have a2 : ∀ x ∈ U, l x ≠ 0 → AnalyticAt ℂ (fun x => if l x = 0 then fderiv ℂ H x e else H x / l x) x := fun x hx c =>
    ((hH x hx).div (l.analyticAt x) c).congr ((l.continuous.continuousAt.eventually_ne c).mono fun y h => (if_neg h).symm)
  refine ⟨_, analytic_patching hU (fun x _ => l.analyticAt x) (fun x hx => ContinuousAt.continuousWithinAt ?_) a2 a1
    fun x _ c => if_pos c, fun x hx => ?_⟩
  · by_cases c : l x = 0
    swap
    · exact (a2 x hx c).continuousAt
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    have t1 : Tendsto (fun y => y - l y • e) (𝓝 x) (𝓝 x) := Continuous.tendsto' (by fun_prop) _ _ (by simp [c])
    have p : 0 < ‖e‖ + 1 := by positivity
    filter_upwards [(tendsto_id.prodMk_nhds t1).eventually ((hH x hx).hasStrictFDerivAt.isLittleO.def (div_pos ε0 p)),
      t1.eventually (hU.mem_nhds hx), Metric.tendsto_nhds.1 (a1 x hx).continuousAt ε ε0] with y bound_iterated k_leq_R_bound card_le_two_pow_T
    rw [if_pos c]
    split_ifs with d
    · exact card_le_two_pow_T
    simp only [id, h0 _ k_leq_R_bound (by simp [he]), sub_zero, sub_sub_cancel, map_smul, norm_smul, smul_eq_mul] at bound_iterated
    rw [dist_eq_norm, div_sub' d, norm_div, div_lt_iff₀ (norm_pos_iff.2 d)]
    refine bound_iterated.trans_lt ?_
    rw [mul_left_comm, mul_comm]
    exact mul_lt_mul_of_pos_right (by rw [div_mul_eq_mul_div, div_lt_iff₀ p]; linarith) (norm_pos_iff.2 d)
  · split_ifs with c
    · rw [h0 x hx c, c, zero_mul]
    · rw [mul_div_cancel₀ _ c]
end
variable {m : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {U : Set ((Fin m → ℂ) × W)}
  {H : (Fin m → ℂ) × W → ℂ}
theorem eventually_nonzero_punctured_nhds (a : ℂ) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), a + t ≠ 0 := by
  by_cases c : a = 0
  · exact eventually_mem_nhdsWithin.mono fun t h => by rwa [c, zero_add]
  · exact (ContinuousAt.eventually_ne (by fun_prop) (by simpa using c)).filter_mono nhdsWithin_le_nhds
theorem int_to_real_matrix_map (hU : IsOpen U) (hc : ContinuousOn H U) (i : Fin m)
    (h : ∀ p ∈ U, p.1 i = 0 → (∀ j, j ≠ i → p.1 j ≠ 0) → H p = 0) : ∀ p ∈ U, p.1 i = 0 → H p = 0 := fun p hp c => by
  have t := (height_inv_real_le_two p (1 - Pi.single i 1, 0)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine tendsto_nhds_unique ((hc.continuousAt (hU.mem_nhds hp)).tendsto.comp t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [t.eventually (hU.mem_nhds hp), eventually_all.2 fun j => eventually_nonzero_punctured_nhds (p.1 j)] with s a b
  exact (h _ a (by simp [c]) fun j d => by simpa [d] using b j).symm
variable [FiniteDimensional ℂ W]
theorem analytic_factorization_by_coordinates (hU : IsOpen U) (hH : AnalyticOnNhd ℂ H U) (h0 : ∀ p ∈ U, ∀ j, p.1 j = 0 → H p = 0) (s : Finset (Fin m)) :
    ∃ H₁, AnalyticOnNhd ℂ H₁ U ∧ ∀ p ∈ U, H p = (∏ j ∈ s, p.1 j) * H₁ p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨H, hH, by simp⟩
  | insert i s hi ih =>
    obtain ⟨H₁, a, b⟩ := ih
    obtain ⟨H₂, c, d⟩ := analytic_division_by_linear_form hU ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ W))
      (e := (Pi.single i 1, 0)) (by simp) a (int_to_real_matrix_map hU a.continuousOn i fun p hp x y =>
        (mul_eq_zero.1 ((b p hp).symm.trans (h0 p hp i x))).resolve_left
          (Finset.prod_ne_zero_iff.2 fun j hj => y j (ne_of_mem_of_not_mem hj hi)))
    exact ⟨H₂, c, fun p hp => by rw [Finset.prod_insert hi, b p hp, d p hp, mul_comm (p.1 i), mul_assoc]; rfl⟩

def theta_log_map (M : ℕ) (q : ℂ) : ℂ := (M / Real.pi : ℝ) * (-I * log q)
variable {M : ℕ} (M0 : 0 < M)
include M0
theorem ex_eq_ad_exp (z : ℂ) : ex (z / (2 * M)) = exp ((Real.pi / M : ℝ) * (I * z)) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [ex]; congr 1; push_cast; field_simp
theorem ex_norm_formula_analytic_inverse_branch (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex_eq_ad_exp M0, norm_exp, re_ofReal_mul, I_mul_re, mul_neg]
theorem ex_inverse_of_theta_log {q : ℂ} (h : q ≠ 0) : ex (theta_log_map M q / (2 * M)) = q := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [ex_eq_ad_exp M0, theta_log_map, show ((Real.pi / M : ℝ) : ℂ) * (I * ((M / Real.pi : ℝ) * (-I * log q))) = -(I * I) * log q by
    push_cast; field_simp, I_mul_I, neg_neg, one_mul, exp_log h]
theorem ex_norm_lt_iff {η : ℝ} (z : ℂ) : ‖ex (z / (2 * M))‖ < Real.exp (Real.pi * η / M) ↔ -η < z.im := by
  rw [ex_norm_formula_analytic_inverse_branch M0, Real.exp_lt_exp, mul_div_right_comm, ← mul_neg, mul_lt_mul_iff_right₀ (by have := Real.pi_pos; positivity),
    neg_lt]
theorem norm_eval_eq_apply {η : ℝ} {q : Fin m → ℂ} (h : q ∈ ball 0 (Real.exp (Real.pi * η / M))) {j} (c : q j ≠ 0) :
    -η < (theta_log_map M (q j)).im := (ex_norm_lt_iff M0 _).1 (by rw [ex_inverse_of_theta_log M0 c]; exact (norm_le_pi_norm q j).trans_lt (mem_ball_zero_iff.1 h))
theorem ex_maps_to_ball {η : ℝ} {z : Fin m → ℂ} (h : ∀ j, -η < (z j).im) :
    (fun j => ex (z j / (2 * M))) ∈ ball 0 (Real.exp (Real.pi * η / M)) :=
  mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => (ex_norm_lt_iff M0 _).2 (h j))

theorem ext {η : ℝ} (eta_pos : 0 < η) {O : Set W} (hO : IsOpen O) {F : (Fin m → ℂ) × W → ℂ}
    (analytic : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, AnalyticAt ℂ F (z, w))
    (affine_transform : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, ∀ n : Fin m → ℤ, F ((fun j => (2 * M * n j : ℂ)) + z, w) = F (z, w))
    (to_onnf_abbrev : ∀ w₀ ∈ O, ∃ (C : ℝ) (c : ℕ), ∀ᶠ w in 𝓝 w₀, ∀ z, (∀ j, -η < (z j).im) → ‖F (z, w)‖ ≤ C * (1 + ‖z‖) ^ c) :
    ∃ Θ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
      (∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, Θ (fun j => ex (z j / (2 * M)), w) = F (z, w)) ∧
      ((∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, ∀ j,
        Tendsto (fun t : ℝ => F ((Pi.single j (I * t) : Fin m → ℂ) + z, w)) atTop (𝓝 0)) →
        ∀ p ∈ ball (0 : Fin m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0) := by
  have hU := (isOpen_ball (x := (0 : Fin m → ℂ)) (ε := Real.exp (Real.pi * η / M))).prod hO
  have MC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have δ0 : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have symplectic_block_embed : ∀ z, ex z ≠ 0 := fun z => exp_ne_zero _
  have xa : ∀ a b : ℂ, ex ((a + b) / (2 * M)) = ex (a / (2 * M)) * ex (b / (2 * M)) := fun a b => by
    rw [ex, add_div, mul_add, exp_add]; rfl
  obtain ⟨G, hG⟩ : ∃ G : (Fin m → ℂ) × W → ℂ, ∀ p, G p = F (fun j => theta_log_map M (p.1 j), p.2) := ⟨_, fun _ => rfl⟩
  have key : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, G (fun j => ex (z j / (2 * M)), w) = F (z, w) := fun z hz w hw => by
    choose n hn using fun j => exp_eq_exp_iff_exists_int.1 (ex_inverse_of_theta_log M0 (symplectic_block_embed (z j / (2 * M))))
    rw [hG, ← affine_transform z hz w hw n]
    congr 2; ext j
    have := mul_left_cancel₀ two_pi_I_ne_zero ((hn j).trans (by ring : _ = 2 * Real.pi * I * (z j / (2 * M) + n j)))
    rw [div_eq_iff (mul_ne_zero two_ne_zero MC)] at this
    refine this.trans ?_
    rw [Pi.add_apply, add_mul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero MC), add_comm, mul_comm]
  have pj : ∀ j p, AnalyticAt ℂ (fun x : (Fin m → ℂ) × W => x.1 j) p := fun j p =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).comp (ContinuousLinearMap.fst ℂ _ W)).analyticAt p
  have aG : ∀ p ∈ ball (0 : Fin m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, ∏ j, p.1 j ≠ 0 → AnalyticAt ℂ G p := fun p hp c => by
    have c := fun j => Finset.prod_ne_zero_iff.1 c j (Finset.mem_univ j)
    have a : AnalyticAt ℂ (fun x : (Fin m → ℂ) × W => (fun j => theta_log_map M (p.1 j) + theta_log_map M (x.1 j / p.1 j), x.2)) p :=
      (analyticAt_pi_iff.2 fun j => analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul
        (AnalyticAt.clog ((pj j p).fun_div analyticAt_const (c j)) (by simp [c j]))))).prod analyticAt_snd
    refine ((analytic _ (fun j => norm_eval_eq_apply M0 hp.1 (c j)) _ hp.2).comp_of_eq a (by simp [c, theta_log_map])).congr ?_
    filter_upwards [hU.mem_nhds hp, eventually_all.2 fun j =>
      ContinuousAt.eventually_ne (g := fun x : (Fin m → ℂ) × W => x.1 j) (by fun_prop) (c j)] with x h1 h2
    have e : ∀ j, ex ((theta_log_map M (p.1 j) + theta_log_map M (x.1 j / p.1 j)) / (2 * M)) = x.1 j := fun j => by
      rw [xa, ex_inverse_of_theta_log M0 (c j), ex_inverse_of_theta_log M0 (div_ne_zero (h2 j) (c j)), mul_div_cancel₀ _ (c j)]
    rw [Function.comp_apply, ← key _ (fun j => (ex_norm_lt_iff M0 _).1 (by
      rw [e]; exact (norm_le_pi_norm x.1 j).trans_lt (mem_ball_zero_iff.1 h1.1))) _ h1.2]
    simp only [e]
  have h_analytic_prod : ∀ p, AnalyticAt ℂ (fun p : (Fin m → ℂ) × W => ∏ j, p.1 j) p := fun p =>
    Finset.analyticAt_fun_prod _ fun j _ => pj j p
  obtain ⟨Θ, a1, a2⟩ := analytic_factorization_by_coordinates hU (analytic_patching (H := fun p => (∏ j, p.1 j) * G p) (H' := 0) hU (fun p _ => h_analytic_prod p) (fun p hp => by
      by_cases c : ∏ j, p.1 j = 0
      swap
      · exact ((h_analytic_prod p).mul (aG p hp c)).continuousAt.continuousWithinAt
      obtain ⟨C, k, hC⟩ := to_onnf_abbrev _ hp.2
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.pi / M := ⟨_, rfl⟩
      rw [← hδ] at δ0
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, c, zero_mul]
      refine squeeze_zero_norm' (a := fun x => √(‖∏ j, x.1 j‖ * (C ^ 2 * ((2 * k).factorial / δ ^ (2 * k) *
        Real.exp (δ * (1 + M + η + m * η)))))) ?_ (Continuous.tendsto' (by fun_prop) _ _ (by simp only [c]; simp))
      filter_upwards [hU.mem_nhds hp, continuous_snd.continuousAt.eventually hC] with x h1 h2
      refine Real.le_sqrt_of_sq_le ?_
      by_cases d : ∏ j, x.1 j = 0
      · simp only [d]; simp
      have d := fun j => Finset.prod_ne_zero_iff.1 d j (Finset.mem_univ j)
      have i_two_ge_one := fun j => norm_eval_eq_apply M0 h1.1 (d j)
      have bound_iterated := h2 _ i_two_ge_one
      have e1 : ‖∏ j, x.1 j‖ = Real.exp (-(δ * ∑ j, (theta_log_map M (x.1 j)).im)) := by
        rw [norm_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => by rw [hδ, ← ex_norm_formula_analytic_inverse_branch M0, ex_inverse_of_theta_log M0 (d j)]
      have s0 : ∑ j, ((theta_log_map M (x.1 j)).im + η) = ∑ j, (theta_log_map M (x.1 j)).im + m * η := by simp [Finset.sum_add_distrib]
      have s1 : 0 ≤ ∑ j, ((theta_log_map M (x.1 j)).im + η) := Finset.sum_nonneg fun j _ => by linarith [i_two_ge_one j]
      have k_leq_R_bound : ‖fun j => theta_log_map M (x.1 j)‖ ≤ M + η + ∑ j, ((theta_log_map M (x.1 j)).im + η) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (norm_le_abs_re_add_abs_im _).trans (by
          have r1 : |(theta_log_map M (x.1 j)).re| ≤ M := by
            rw [theta_log_map, re_ofReal_mul, neg_mul, neg_re, I_mul_re, neg_neg, log_im, abs_mul, abs_of_nonneg (by positivity),
              div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
            exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (Nat.cast_nonneg M)
          have r2 := Finset.single_le_sum (f := fun j => (theta_log_map M (x.1 j)).im + η) (fun j _ => by linarith [i_two_ge_one j])
            (Finset.mem_univ j)
          have minimum_exponential_sum_implies_zero_derivative : |(theta_log_map M (x.1 j)).im| ≤ η + ∑ j, ((theta_log_map M (x.1 j)).im + η) := abs_le.2 ⟨by linarith [i_two_ge_one j], by linarith⟩
          linarith)
      rw [s0] at k_leq_R_bound
      have n0 := norm_nonneg fun j => theta_log_map M (x.1 j)
      rw [← hG] at bound_iterated
      generalize ‖fun j => theta_log_map M (x.1 j)‖ = u at bound_iterated k_leq_R_bound n0
      generalize ∑ j, (theta_log_map M (x.1 j)).im = T at e1 k_leq_R_bound
      have card_le_two_pow_T := (Real.pow_div_factorial_le_exp (δ * (1 + u)) (by positivity) (2 * k)).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith : 1 + u ≤ 1 + M + η + m * η + T) δ0.le))
      rw [div_le_iff₀ (by positivity), mul_pow, mul_add δ _ T, Real.exp_add, ← le_div_iff₀' (by positivity)] at card_le_two_pow_T
      rw [norm_mul, mul_pow, sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [e1, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) bound_iterated 2).trans ?_
      rw [mul_pow, ← pow_mul, mul_comm k]
      exact (mul_le_mul_of_nonneg_left card_le_two_pow_T (sq_nonneg C)).trans_eq (by ring))
    (fun p hp c => (h_analytic_prod p).mul (aG p hp c)) analyticOnNhd_const fun p _ c => by rw [c, zero_mul]; rfl)
    (fun p _ j c => by rw [Finset.prod_eq_zero (Finset.mem_univ j) c, zero_mul]) Finset.univ
  have val : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, Θ (fun j => ex (z j / (2 * M)), w) = F (z, w) := fun z hz w hw =>
    (mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => symplectic_block_embed _) (a2 (_, w) ⟨ex_maps_to_ball M0 hz, hw⟩)).symm.trans (key z hz w hw)
  refine ⟨Θ, a1, val, fun h p hp ⟨i, c⟩ => int_to_real_matrix_map hU a1.continuousOn i (fun p hp c d => ?_) p hp c⟩
  have hz : ∀ j, -η < (theta_log_map M (p.1 j)).im := fun j => by
    by_cases e : j = i
    · rw [e, c]; simpa [theta_log_map]
    · exact norm_eval_eq_apply M0 hp.1 (d j e)
  refine tendsto_nhds_unique ((a1 p hp).continuousAt.tendsto.comp (f := fun t : ℝ => (fun j =>
    ex (((Pi.single i (I * t) : Fin m → ℂ) + (fun j => theta_log_map M (p.1 j)) : Fin m → ℂ) j / (2 * M)), p.2))
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun j => ?_) tendsto_const_nhds)) ((h _ hz _ hp.2 i).congr' ?_)
  · by_cases e : j = i
    · rw [e, c, tendsto_zero_iff_norm_tendsto_zero]
      simp only [ex_norm_formula_analytic_inverse_branch M0, Pi.add_apply, Pi.single_eq_same, c, theta_log_map, log_zero, mul_zero, add_zero, I_mul_im, ofReal_re]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop δ0)
    · simp only [Pi.add_apply, Pi.single_eq_of_ne e, zero_add, ex_inverse_of_theta_log M0 (d j e), tendsto_const_nhds]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine (val _ (fun j => ?_) _ hp.2).symm
    have := hz j
    by_cases e : j = i
    · subst e; simp only [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]; linarith
    · simpa only [Pi.add_apply, Pi.single_eq_of_ne e, zero_add]

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
