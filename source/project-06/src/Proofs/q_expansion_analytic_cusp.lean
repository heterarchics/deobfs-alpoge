module
public import Proofs.mv_power_series_eval
public import Proofs.theta_transform_asymptotics
public import Proofs.log_theta_series_coeff
public import Proofs.qparam_log_expansion

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold Nat

private theorem power_series_analytic_and_derivatives {a : ℕ → ℂ} {z₀ : ℂ} (h₀ : z₀ ≠ 0)
    (h : Summable fun n => a n * z₀ ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 ∧
      ∀ n, iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have delta_bound_hypothesis : (‖z₀‖₊ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable_norm ((summable_norm_iff.mpr h).congr fun n => ?_)
    simp [P, norm_pow]
  have hP := P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simpa using h₀) delta_bound_hypothesis)
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [hsum] at hP
  refine ⟨hP.analyticAt, fun n => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [P, nsmul_eq_mul]

private theorem eventually_at_im_infty_of_im_gt {P : ℍ → Prop} (h : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ) :
    ∀ᶠ τ in atImInfty, P τ := by
  obtain ⟨Y, hY⟩ := h
  exact (atImInfty_mem _).mpr ⟨Y + 1, fun τ hτ => hY τ (by linarith)⟩

private theorem im_gt_of_eventually_at_im_infty {P : ℍ → Prop} (h : ∀ᶠ τ in atImInfty, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp h
  exact ⟨Y, fun τ hτ => hY τ hτ.le⟩

private theorem q_expansion_uniqueness {h : ℝ} (hh : 0 < h) {b c : ℕ → ℂ} {f : ℍ → ℂ}
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ))
    (hc : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => c n * qParam h τ ^ n) (f τ)) : b = c := by
  obtain ⟨τ, witt_map_poly_in_submodule, h_bound_42⟩ := (hb.and hc).exists
  obtain ⟨index_map_fin2_to_fin7, fourier_transform_sum_b_identity⟩ := power_series_analytic_and_derivatives (qParam_ne_zero _) witt_map_poly_in_submodule.summable
  obtain ⟨ac, derivation_lift_to_poly⟩ := power_series_analytic_and_derivatives (qParam_ne_zero _) h_bound_42.summable
  have hq : Tendsto (fun τ : ℍ => qParam h τ) atImInfty (𝓝[≠] 0) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z => ∑' n, b n * z ^ n) =ᶠ[𝓝 0] fun z => ∑' n, c n * z ^ n := by
    refine (index_map_fin2_to_fin7.frequently_eq_iff_eventually_eq ac).mp (hq.frequently ?_)
    exact ((hb.and hc).mono fun τ hτ => hτ.1.tsum_eq.trans hτ.2.tsum_eq.symm).frequently
  funext n
  have h1 := homogeneous_form_eval_diophantine_approximation_main_2.iteratedDeriv_eq n
  rw [fourier_transform_sum_b_identity, derivation_lift_to_poly] at h1
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h1

private theorem q_expansion_extends_periodic_mdiff {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ}
    (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  obtain ⟨τ₀, h₀⟩ := ha.exists
  have han := (power_series_analytic_and_derivatives (qParam_ne_zero _) h₀.summable).1
  have hlim := (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr'
    (ha.mono fun τ hτ => hτ.tsum_eq)
  have hq := hasSum_qExpansion hh (periodic_comp_ofComplex hper) hG (hlim.isBigO_one ℝ)
  rw [q_expansion_uniqueness hh ha (.of_forall hq)]
  exact hq τ

private theorem has_sum_shift_by_u {a : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun n => a n * z ^ n) s) (u : ℕ) :
    HasSum (fun n => (if n < u then 0 else a (n - u)) * z ^ n) (z ^ u * s) := by
  rw [← hasSum_nat_add_iff' u, Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi],
    sub_zero]
  convert h.mul_left (z ^ u) using 2 with n
  simp [pow_add]
  ring

private theorem q_expansion_coefficient_shift_by_d {h : ℝ} (hh : 0 < h) {a b : ℕ → ℂ} {f : ℍ → ℂ}
    {d : ℤ} (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n)
      (qParam h τ ^ d * f τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ)) (k : ℕ) :
    a k = if (k : ℤ) < d then 0 else b ((k : ℤ) - d).toNat := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have h1 := q_expansion_uniqueness hh ha (hb.mono fun τ hτ => by
      simpa only [zpow_natCast] using has_sum_shift_by_u hτ u)
    rw [h1]
    simp
  · have h1 := q_expansion_uniqueness hh hb (ha.mono fun τ hτ => by
      have h2 := has_sum_shift_by_u hτ u
      rwa [_root_.zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ (qParam_ne_zero _))]
        at h2)
    have h3 : ((k : ℤ) - -(u : ℤ)).toNat = k + u := by omega
    have h4 : ¬(k : ℤ) < -(u : ℤ) := by omega
    rw [h3, h1]
    simp [h4]

private def analytic_mdiff_up_to_order (i : ℕ) (F : ℍ → ℂ → ℂ) : Prop :=
  (∀ w, AnalyticAt ℂ (F w) 0) ∧ ∀ j < i, MDiff fun w => iteratedDeriv j (F w) 0

section manifold_structure

variable {i : ℕ} {F G : ℍ → ℂ → ℂ}

private theorem analytic_mdiff_up_to_order.const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : analytic_mdiff_up_to_order i fun _ => f :=
  ⟨fun _ => hf, fun _ _ => mdifferentiable_const⟩

private theorem analytic_mdiff_up_to_order.analytic_mdiff_meromorphic_function {s : ℍ → ℂ} (hs : MDiff s) : analytic_mdiff_up_to_order i fun w _ => s w := by
  refine ⟨fun _ => analyticAt_const, fun j _ => ?_⟩
  simp only [iteratedDeriv_const]
  split_ifs
  · exact hs
  · exact mdifferentiable_const

private theorem analytic_mdiff_up_to_order.congr (hF : analytic_mdiff_up_to_order i F) (h : ∀ w, F w =ᶠ[𝓝 0] G w) : analytic_mdiff_up_to_order i G :=
  ⟨fun w => (hF.1 w).congr (h w), fun j hj => by
    simpa only [fun w => (h w).iteratedDeriv_eq j] using hF.2 j hj⟩

private theorem analytic_mdiff_up_to_order.sub_2 (hF : analytic_mdiff_up_to_order i F) (hG : analytic_mdiff_up_to_order i G) :
    analytic_mdiff_up_to_order i fun w z => F w z - G w z := by
  refine ⟨fun w => (hF.1 w).sub (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_sub (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  exact (hF.2 j hj).sub (hG.2 j hj)

private theorem analytic_mdiff_up_to_order.mul (hF : analytic_mdiff_up_to_order i F) (hG : analytic_mdiff_up_to_order i G) :
    analytic_mdiff_up_to_order i fun w z => F w z * G w z := by
  refine ⟨fun w => (hF.1 w).mul (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_mul (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine DifferentiableOn.fun_sum (u := Finset.range (j + 1)) fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  exact UpperHalfPlane.mdifferentiable_iff.mp
    ((mdifferentiable_const.mul (hF.2 l (by omega))).mul (hG.2 (j - l) (by omega)))

private theorem analytic_mdiff_up_to_order.pow (hF : analytic_mdiff_up_to_order i F) (n : ℕ) : analytic_mdiff_up_to_order i fun w z => F w z ^ n := by
  induction n with
  | zero => simpa using analytic_mdiff_up_to_order.const (i := i) (f := fun _ => (1 : ℂ)) analyticAt_const
  | succ n ih => simpa [pow_succ] using ih.mul hF

private theorem analytic_mdiff_up_to_order.analytic_family_deriv (hF : analytic_mdiff_up_to_order (i + 1) F) : analytic_mdiff_up_to_order i fun w => deriv (F w) :=
  ⟨fun w => (hF.1 w).deriv, fun j hj => by
    simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (by omega)⟩

private theorem analytic_mdiff_up_to_order.analytic_family_criterion (han : ∀ w, AnalyticAt ℂ (F w) 0) (h0 : MDiff fun w => F w 0)
    (hd : ∀ i, analytic_mdiff_up_to_order i F → analytic_mdiff_up_to_order i fun w => _root_.deriv (F w)) (i : ℕ) : analytic_mdiff_up_to_order i F := by
  induction i with
  | zero => exact ⟨han, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    refine ⟨han, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h0
    · simpa only [iteratedDeriv_succ'] using (hd i ih).2 j (by omega)

private theorem analytic_mdiff_up_to_order.exp (hF : ∀ i, analytic_mdiff_up_to_order i F) (i : ℕ) :
    analytic_mdiff_up_to_order i fun w z => Complex.exp (F w z) := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  refine analytic_mdiff_up_to_order.analytic_family_criterion (fun w => ((hF 0).1 w).cexp) (UpperHalfPlane.mdifferentiable_iff.mpr
    (UpperHalfPlane.mdifferentiable_iff.mp h0).cexp) (fun i hi => ?_) i
  refine (hi.mul (hF (i + 1)).analytic_family_deriv).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt] with z hz
  exact (deriv_cexp hz.differentiableAt).symm

private theorem analytic_mdiff_up_to_order.analytic_family_inv (hF : ∀ i, analytic_mdiff_up_to_order i F) (kernel_nonzero : ∀ w, F w 0 ≠ 0) (i : ℕ) :
    analytic_mdiff_up_to_order i fun w z => (F w z)⁻¹ := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  have h1 : MDiff fun w => (F w 0)⁻¹ := by
    convert (mdifferentiable_const (c := (1 : ℂ))).div h0 kernel_nonzero using 2
    simp
  refine analytic_mdiff_up_to_order.analytic_family_criterion (fun w => ((hF 0).1 w).inv (kernel_nonzero w)) h1 (fun i hi => ?_) i
  refine (((analytic_mdiff_up_to_order.const (f := fun _ => (-1 : ℂ)) analyticAt_const).mul
    (hF (i + 1)).analytic_family_deriv).mul (hi.pow 2)).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt,
    ((hF 0).1 w).continuousAt.eventually_ne (kernel_nonzero w)] with z hz norm_nonneg_z
  rw [deriv_inv'' hz.differentiableAt norm_nonneg_z, Pi.inv_apply]
  field_simp

private theorem analytic_mdiff_up_to_order.analytic_family_int_pow (hF : ∀ i, analytic_mdiff_up_to_order i F) (kernel_nonzero : ∀ w, F w 0 ≠ 0) (n : ℤ) (i : ℕ) :
    analytic_mdiff_up_to_order i fun w z => F w z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (hF i).pow m
  · simpa using (analytic_mdiff_up_to_order.analytic_family_inv hF kernel_nonzero i).pow m

private theorem analytic_mdiff_up_to_order.analytic_family_summable_series {a : ℕ → ℍ → ℂ} (ha : ∀ n, MDiff (a n))
    (hs : ∀ w, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ Summable fun n => a n w * z₀ ^ n) :
    analytic_mdiff_up_to_order i fun w z => ∑' n, a n w * z ^ n := by
  choose z₀ h₀ hs using hs
  refine ⟨fun w => (power_series_analytic_and_derivatives (h₀ w) (hs w)).1, fun j _ => ?_⟩
  simp only [fun w => (power_series_analytic_and_derivatives (h₀ w) (hs w)).2 j]
  exact mdifferentiable_const.mul (ha j)

end manifold_structure

private theorem qexp_taylor_convergence {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * qParam h τ ^ n) (f (qParam h τ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  convert Complex.hasSum_taylorSeries_on_ball
    (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt) hτ using 2 with n
  simp only [sub_zero, smul_eq_mul]
  ring

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private lemma map_mul_psi_det_eq_t (g : SL(2, ℤ)) (ψ : mat2_zmod_p p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma coefficient_factorization_valuation_height_bounds_5 (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    main_expression_two_var c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) * eisenstein_series_factor c ψ m₀ τ₁ τ₂ *
      Complex.exp (-single_log_series 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (single_log_series 0 c ψ τ₁)
  rw [main_expression_two_var, eisenstein_series_factor, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma good_coefficient_system.q_expansion_formula (H : good_coefficient_system t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    main_formula c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ exponent_a c ψ m₀ N₀ *
      (eisenstein_series_factor c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.modular_form_expansion_identity ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have delta_ne_zero := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (single_log_series 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have h_sq_le_pow4 : Complex.exp (24 * single_log_series 0 c ψ τ₁) = Complex.exp (single_log_series 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ exponent_a c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (level_factor ψ + p)) / (qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((level_factor ψ : ℤ) + p) = ((N₀ * (level_factor ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [exponent_a, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * weighted_cocycle_sum 0 c ψ m₀ = weighted_cocycle_sum 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (level_factor ψ + p)) =
      (discriminant_modular_form_valuation_height_bounds_5 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (single_log_series 0 c ψ τ₁) ^ 24 := by
    rw [← hU, h_sq_le_pow4]
    field_simp
  have hA : qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [main_formula, coefficient_factorization_valuation_height_bounds_5, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀ = J
  generalize qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * eisenstein_series_factor c ψ m₀ τ₁ τ₂ ^ 24 *
    discriminant_modular_form_valuation_height_bounds_5 0 ψ τ₁ ^ N₀ * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

private theorem qparam_frobenius (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem meromorphic_valuation_height_bounds_5_2 : MDiff modular_j_invariant_ratio :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

private theorem discriminant_composition_meromorphic {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hasFDeriv_im_of_hasDerivAt : ∀ z : ℂ, 0 < z.im → 0 < (m z).im) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex (m τ)) := by
  have hΔ : DifferentiableOn ℂ (ModularForm.discriminant ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  refine UpperHalfPlane.mdifferentiable_iff.mpr
    ((hΔ.comp hm.differentiableOn hasFDeriv_im_of_hasDerivAt).congr fun z hz => ?_)
  simp [ofComplex_apply_of_im_pos hz]

private theorem meromorphic_valuation_height_bounds_5_3 (k : Fin 2) (ψ : mat2_zmod_p p) : MDiff (discriminant_modular_form_valuation_height_bounds_5 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold discriminant_modular_form_valuation_height_bounds_5
  split_ifs with h
  · exact discriminant_composition_meromorphic (m := fun z => (p : ℂ) * z) (by fun_prop)
      fun z hz => by simpa using mul_pos hp hz
  all_goals
    refine discriminant_composition_meromorphic (m := fun z => (z + _) / (p : ℂ)) (by fun_prop)
      fun z hz => ?_
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hz hp

private theorem exists_analytic_j_function : ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 1 ∧
    ∀ τ : ℍ, J (qParam p τ) = qParam p τ ^ p * modular_j_invariant_ratio τ := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.j_function_integer_coefficients
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨han, hd⟩ := power_series_analytic_and_derivatives (qParam_ne_zero _) (ha I).summable
  refine ⟨fun z => ∑' n, (a n : ℂ) * (z ^ p) ^ n,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), ?_, fun τ => ?_⟩
  · simpa [zero_pow hp, ha0] using hd 0
  · simp only [← qparam_frobenius]
    exact (ha τ).tsum_eq

private theorem exists_analytic_discriminant_factor : ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
    ∀ τ : ℍ, ModularForm.discriminant τ = qParam p τ ^ p * D (qParam p τ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have han := (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticAt
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine ⟨fun z => ∏' n, (1 - (z ^ p) ^ (n + 1)) ^ 24,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), by simp [zero_pow hp], fun τ => ?_⟩
  simp only [← qparam_frobenius]
  exact ModularForm.discriminant_eq_q_prod τ

private theorem eventually_separated (τ₂ : ℍ) : ∀ᶠ τ₁ in atImInfty, modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, left_kernel_of_one_minus_eps, j_squared_eq_neg_one, h_mem_12⟩ := exists_analytic_j_function (p := 2)
  have hc : ContinuousAt (fun z => J z - z ^ 2 * modular_j_invariant_ratio τ₂) 0 := left_kernel_of_one_minus_eps.continuousAt.sub (by fun_prop)
  filter_upwards [(qParam_tendsto_atImInfty (h := (2 : ℕ)) (by norm_num)).eventually
    (hc.eventually_ne (y := 0) (by simp [j_squared_eq_neg_one]))] with τ₁ h₁ h
  exact h₁ (by rw [h_mem_12, h, sub_self])

private theorem good_coefficient_system.exists_power_series_expansion (H : good_coefficient_system t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) {A : ℕ} (hA : exponent_b 0 c ψ m₀ N₀ ≤ A) :
    ∃ Φ : ℍ → ℂ → ℂ, (∀ i, analytic_mdiff_up_to_order i Φ) ∧ ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      Φ τ₂ (qParam p τ₁) = qParam p τ₁ ^ A * main_formula c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨h, non_splitting_chain, -, nonvanishing_log_representation⟩ := H.existence_modular_function_properties
  obtain ⟨J, left_kernel_of_one_minus_eps, j_squared_eq_neg_one, h_mem_12⟩ := exists_analytic_j_function (p := p)
  obtain ⟨D, hD, hD0, h_bound_18⟩ := exists_analytic_discriminant_factor (p := p)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have homogeneous_form_eval_diophantine_approximation_main_2 := fun τ₂ => eventually_at_im_infty_of_im_gt (nonvanishing_log_representation ψ hψ τ₂)
  have hs : MDiff fun w : ℍ => ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminant_modular_form_valuation_height_bounds_5 1 ψ w /
      ModularForm.discriminant w) ^ N₀ :=
    ((mdifferentiable_const.mul (meromorphic_valuation_height_bounds_5_3 1 ψ)).div
      (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero).pow N₀
  have h_admissible_representability : ∀ i, analytic_mdiff_up_to_order i fun w z => ∑' M, h ψ M w * z ^ M := fun i =>
    analytic_mdiff_up_to_order.analytic_family_summable_series (non_splitting_chain ψ) fun w => (homogeneous_form_eval_diophantine_approximation_main_2 w).exists.elim fun τ hτ => ⟨_, qParam_ne_zero _, hτ.1⟩
  have hj : ∀ i, analytic_mdiff_up_to_order i fun w z => J z - z ^ p * modular_j_invariant_ratio w := fun i =>
    (analytic_mdiff_up_to_order.const left_kernel_of_one_minus_eps).sub_2 ((analytic_mdiff_up_to_order.const (analyticAt_id.pow p)).mul
      (analytic_mdiff_up_to_order.analytic_mdiff_meromorphic_function meromorphic_valuation_height_bounds_5_2))
  have hD' : AnalyticAt ℂ
      (fun z => z ^ a * ((D z ^ 2) ^ N₀)⁻¹ * (D z ^ (c ψ 0 0 - 2 * N₀))⁻¹) 0 :=
    ((analyticAt_id.pow a).mul (((hD.pow 2).pow N₀).inv (by simp [hD0]))).mul
      ((hD.zpow (by simp [hD0])).inv (by simp [hD0]))
  refine ⟨_, fun i => (((analytic_mdiff_up_to_order.const hD').mul ((analytic_mdiff_up_to_order.exp h_admissible_representability i).pow 24)).mul
    (analytic_mdiff_up_to_order.analytic_mdiff_meromorphic_function hs)).mul (analytic_mdiff_up_to_order.analytic_family_int_pow hj (fun w => by simp [j_squared_eq_neg_one, hp])
      (-quadratic_exponent_sum c ψ m₀) i), fun τ₂ => (homogeneous_form_eval_diophantine_approximation_main_2 τ₂).mono fun τ₁ h₁ => ?_⟩
  have hT : qParam p τ₁ ≠ 0 := qParam_ne_zero _
  have exp_nilpotent_intertiner : qParam p τ₁ ^ a * ((qParam p τ₁ ^ p) ^ 2) ^ N₀ = qParam p τ₁ ^ A *
      qParam p τ₁ ^ exponent_a c ψ m₀ N₀ * (qParam p τ₁ ^ p) ^ quadratic_exponent_sum c ψ m₀ := by
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
    congr 1
    rw [← ha, exponent_b, exponent_a]
    push_cast
    ring
  have hE : (qParam p τ₁ ^ p) ^ quadratic_exponent_sum c ψ m₀ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hT)
  have h_d_nonempty : D (qParam p τ₁) ≠ 0 := fun h0 =>
    ModularForm.discriminant_ne_zero τ₁ (by rw [h_bound_18, h0, mul_zero])
  have hK : D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 := zpow_ne_zero _ h_d_nonempty
  rw [H.q_expansion_formula ht hψ, (div_eq_iff (pow_ne_zero p hT)).2 ((h_bound_18 τ₁).trans (mul_comm _ _))]
  generalize D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) = k at hK ⊢
  rw [← h₁.2, h_mem_12, ← mul_sub, _root_.zpow_neg, mul_zpow, h_bound_18 τ₁,
    (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hT)))).mpr exp_nilpotent_intertiner, mul_pow, mul_pow,
    mul_inv, div_eq_mul_inv _ ((modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀)]
  generalize ((modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀)⁻¹ = K
  generalize ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ₂ /
      ModularForm.discriminant τ₂) ^ N₀ = s
  generalize (qParam p τ₁ ^ p) ^ quadratic_exponent_sum c ψ m₀ = E at hE ⊢
  field_simp

private theorem iterated_summable_finsupp_rearrangement {s : (Fin 2 →₀ ℕ) → ℂ} {x y v : ℂ} (hx : x ≠ 0)
    (h : HasSum (fun e : Fin 2 →₀ ℕ => s e * x ^ e 0 * y ^ e 1) v) :
    (∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) ∧
      HasSum (fun k => (∑' j, s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) * x ^ k) v := by
  have h1 : HasSum (fun e : ℕ × ℕ =>
      s (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) * y ^ e.2 * x ^ e.1) v := by
    convert (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr h using 2 with e
    have he : (finTwoArrowEquiv' ℕ).symm e = Finsupp.single 0 e.1 + Finsupp.single 1 e.2 := by
      ext l
      fin_cases l <;> simp
    simp only [Function.comp_apply, he]
    simp
    ring
  have h2 : ∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j := fun k =>
    (summable_mul_right_iff (pow_ne_zero k hx)).mp (h1.summable.prod_factor k)
  exact ⟨h2, h1.prod_fiberwise fun k => (h2 k).hasSum.mul_right (x ^ k)⟩

theorem good_coefficient_system.exists_sl2equivariant_qexpansion (H : good_coefficient_system t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ k, exponent_b k c ψ m₀ N₀ ≤ A) :
    ∃ (zeta_norm_bounds : mat2_zmod_p p → ℕ → ℍ → ℂ) (S : mat2_zmod_p p → MvPowerSeries (Fin 2) (teichmuller_ring p)),
      ∀ ψ : mat2_zmod_p p, ψ.det = t → q_expansion_convergence A (main_formula c ψ m₀ N₀) (S ψ) ∧
        (∀ k, qparam_expansion_property p A (zeta_norm_bounds ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            teichmuller_ring p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, zeta_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) <
              exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - exponent_a c ψ m₀ N₀
            then 0
          else zeta_norm_bounds ψ ((k : ℤ) - (exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            exponent_a c ψ m₀ N₀)).toNat τ) ∧
        ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
          HasSum (fun k => zeta_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k)
            (qParam p τ₁ ^ A * main_formula c ψ m₀ N₀ τ₁ τ₂) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨G, hG, -⟩ := H.existence_of_equivariant_power_series ht hA
  choose! Φ hΦ h_mem_10 using fun (ψ : mat2_zmod_p p) (hψ : ψ.det = t) =>
    H.exists_power_series_expansion ht hψ (hA ψ hψ 0)
  obtain ⟨zeta_norm_bounds, hrf⟩ : ∃ zeta_norm_bounds : mat2_zmod_p p → ℕ → ℍ → ℂ,
      ∀ ψ k τ, zeta_norm_bounds ψ k τ = (k ! : ℂ)⁻¹ * iteratedDeriv k (Φ ψ τ) 0 := ⟨_, fun _ _ _ => rfl⟩
  have hsum : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      HasSum (fun k => zeta_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k)
        (qParam p τ₁ ^ A * main_formula c ψ m₀ N₀ τ₁ τ₂) := fun ψ hψ τ₂ => by
    filter_upwards [qexp_taylor_convergence hp0 ((hΦ ψ hψ 0).1 τ₂), h_mem_10 ψ hψ τ₂] with τ₁ h₁ h₂
    simpa only [hrf, h₂] using h₁
  have analyticity_hyp : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      zeta_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
        if (k : ℤ) < exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          exponent_a c ψ m₀ N₀ then 0
        else zeta_norm_bounds ψ ((k : ℤ) - (exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          exponent_a c ψ m₀ N₀)).toNat τ := fun ψ hψ g k τ => by
    refine q_expansion_coefficient_shift_by_d hp0
      (a := fun k => zeta_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ)) ?_ (hsum ψ hψ τ) k
    filter_upwards [hsum _ ((map_mul_psi_det_eq_t g ψ).trans hψ) (g • τ),
      eventually_at_im_infty_of_im_gt (H.sl2_transformation_law ht hψ g τ)] with τ₁ h₁ h₂
    rwa [h₂, mul_left_comm] at h₁
  refine ⟨zeta_norm_bounds, fun ψ => eisenstein_product_def c ψ m₀ * G ψ, fun ψ hψ => ⟨hG ψ hψ, fun k => ?_, analyticity_hyp ψ hψ,
    fun τ₂ => im_gt_of_eventually_at_im_infty ((hsum ψ hψ τ₂).mono fun τ₁ h₁ _ => h₁)⟩⟩
  have non_splitting_chain : MDiff (zeta_norm_bounds ψ k) := by
    rw [funext (hrf ψ k)]
    exact mdifferentiable_const.mul ((hΦ ψ hψ (k + 1)).2 k k.lt_succ_self)
  have hq : MDiff fun τ : ℍ => qParam p τ :=
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((differentiable_qParam (h := p)).differentiableOn.congr fun z hz => by
        simp [ofComplex_apply_of_im_pos hz])
  refine ⟨non_splitting_chain, q_expansion_extends_periodic_mdiff hp0 ((hq.pow A).mul non_splitting_chain) (fun τ => ?_) ?_⟩
  · have hT : (ModularGroup.T ^ (p : ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h1 := analyticity_hyp ψ hψ (ModularGroup.T ^ (p : ℤ)) k τ
    rw [hT, one_mul, modular_T_zpow_smul, sub_self, Int.cast_natCast] at h1
    have h2 : qParam p (((p : ℝ) +ᵥ τ : ℍ) : ℂ) = qParam p τ := by
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [coe_vadd, qParam, qParam, ← Complex.exp_periodic (2 * π * Complex.I * τ / (p : ℝ))]
      congr 1
      push_cast
      field_simp
      ring
    have h3 : ¬(k : ℤ) < 0 := by omega
    simp only [Pi.mul_apply, Pi.pow_apply, h1, h2, h3, ↓reduceIte, sub_zero, Int.toNat_natCast]
  · obtain ⟨Y, hY⟩ := hG ψ hψ
    refine eventually_at_im_infty_of_im_gt ⟨Y, fun τ₂ h₂ => ?_⟩
    have hrows := ((eventually_at_im_infty_of_im_gt ⟨Y, fun τ₁ h₁ => hY τ₁ τ₂ h₁ h₂⟩).and
      (eventually_separated τ₂)).mono fun τ₁ h₁ => iterated_summable_finsupp_rearrangement (qParam_ne_zero _) (h₁.1 h₁.2)
    have heq := q_expansion_uniqueness hp0 (hrows.mono fun τ₁ h₁ => h₁.2)
      (c := fun k => qParam p τ₂ ^ A * zeta_norm_bounds ψ k τ₂) ((hsum ψ hψ τ₂).mono fun τ₁ h₁ => by
        convert h₁.mul_left (qParam p τ₂ ^ A) using 1
        · funext n
          ring
        · ring)
    obtain ⟨τ₁, h₁⟩ := hrows.exists
    have h₃ := (h₁.1 k).hasSum
    rwa [congrFun heq k] at h₃

end valuation_height_bounds_3
