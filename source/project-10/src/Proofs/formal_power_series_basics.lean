module
public import Proofs.formal_group_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology PowerSeries

section Taylor

private def has_formal_power_series_at (f : ℂ → ℂ) (s : ℂ⟦X⟧) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => coeff n s * q ^ n) (f q)

private lemma has_formal_power_series_at.has_formal_power_series_implies_hasFPowerSeriesAt {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_formal_power_series_at f s) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with q hq
  simpa [smul_eq_mul, mul_comm] using hq

private lemma has_formal_power_series_at.has_formal_power_series_implies_analytic {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_formal_power_series_at f s) : AnalyticAt ℂ f 0 :=
  h.has_formal_power_series_implies_hasFPowerSeriesAt.analyticAt

private lemma has_formal_power_series_at.unique_2 {f : ℂ → ℂ} {s s' : ℂ⟦X⟧} (h : has_formal_power_series_at f s) (h' : has_formal_power_series_at f s') :
    s = s' := by
  have e := h.has_formal_power_series_implies_hasFPowerSeriesAt.eq_formalMultilinearSeries h'.has_formal_power_series_implies_hasFPowerSeriesAt
  ext n
  simpa using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) e

private lemma has_formal_power_series_at.congr {f g : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_formal_power_series_at f s) (e : f =ᶠ[𝓝 0] g) :
    has_formal_power_series_at g s := by
  filter_upwards [h, e] with q hq hfg
  rwa [← hfg]

private lemma has_formal_power_series_at.has_sum_abs_summable {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_formal_power_series_at f s) :
    ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun n : ℕ => ‖coeff n s * q ^ n‖ := by
  obtain ⟨r, hr⟩ := h.has_formal_power_series_implies_hasFPowerSeriesAt
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq
  have := (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s).summable_norm_apply
    (x := q) (lt_of_lt_of_le hq hr.r_le)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

private lemma constant_has_formal_power_series (c : ℂ) : has_formal_power_series_at (fun _ => c) (C c) := by
  refine Eventually.of_forall fun q => ?_
  have := hasSum_single (f := fun n : ℕ => coeff n (C c) * q ^ n) 0
    (fun n hn => by simp [coeff_C, hn])
  simpa using this

private lemma has_formal_power_series_at.add {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : has_formal_power_series_at f s) (hg : has_formal_power_series_at g t) :
    has_formal_power_series_at (f + g) (s + t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [add_mul] using h1.add h2

private lemma has_formal_power_series_at.sub_2 {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : has_formal_power_series_at f s) (hg : has_formal_power_series_at g t) :
    has_formal_power_series_at (f - g) (s - t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [sub_mul] using h1.sub h2

private lemma has_formal_power_series_at.mul {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : has_formal_power_series_at f s) (hg : has_formal_power_series_at g t) :
    has_formal_power_series_at (f * g) (s * t) := by
  filter_upwards [hf, hg, hf.has_sum_abs_summable, hg.has_sum_abs_summable] with q h1 h2 n1 shift_two
  have e : (fun n : ℕ => coeff n (s * t) * q ^ n) = fun n =>
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        coeff kl.1 s * q ^ kl.1 * (coeff kl.2 t * q ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_beta => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_beta
    rw [← exists_compatible_beta, pow_add]
    ring
  rw [e, Pi.mul_apply, ← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 shift_two]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 shift_two).of_norm.hasSum

private lemma has_formal_power_series_at.pow {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_formal_power_series_at f s) (n : ℕ) :
    has_formal_power_series_at (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using constant_has_formal_power_series 1
  | succ n ih => simpa [pow_succ] using ih.mul h

private noncomputable def taylor_series_valuation_height_bounds_5 (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

private lemma analytic_at_taylor_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    has_formal_power_series_at f (taylor_series_valuation_height_bounds_5 f) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hq
  convert this using 1
  funext n
  simp only [taylor_series_valuation_height_bounds_5, coeff_mk, sub_zero, smul_eq_mul]
  ring

private lemma taylor_series_constant_coeff (f : ℂ → ℂ) : constantCoeff (taylor_series_valuation_height_bounds_5 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [taylor_series_valuation_height_bounds_5]

private lemma has_formal_power_series_at.analytic_at_deriv {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_formal_power_series_at f s) :
    has_formal_power_series_at (deriv f) (PowerSeries.derivative s) := by
  have hf := h.has_formal_power_series_implies_analytic
  have hs : s = taylor_series_valuation_height_bounds_5 f := h.unique_2 (analytic_at_taylor_series hf)
  suffices e : PowerSeries.derivative s = taylor_series_valuation_height_bounds_5 (deriv f) by
    rw [e]; exact analytic_at_taylor_series hf.deriv
  ext n
  rw [hs, coeff_derivative]
  simp only [taylor_series_valuation_height_bounds_5, coeff_mk, Nat.factorial_succ, iteratedDeriv_succ']
  push_cast
  field_simp

end Taylor

section interval_difference_bound

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private noncomputable def weierstrass_p_normalized (z : ℂ) : ℂ := L.weierstrassP z - W.b₂ / 12

private noncomputable def weierstrass_zeta_normalized (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * weierstrass_p_normalized W L z - W.a₃) / 2

private noncomputable def weierstrass_phi (z : ℂ) : ℂ :=
  1 + z ^ 2 * L.weierstrassPExcept 0 z - z ^ 2 * W.b₂ / 12

private noncomputable def weierstrass_psi (z : ℂ) : ℂ :=
  (-2 + z ^ 3 * L.derivWeierstrassPExcept 0 z - W.a₁ * z * weierstrass_phi W L z - W.a₃ * z ^ 3) / 2

private noncomputable def weierstrass_ode_num (z : ℂ) : ℂ := -(z * weierstrass_phi W L z) / weierstrass_psi W L z

private noncomputable def weierstrass_ode_denom (z : ℂ) : ℂ := -z ^ 3 / weierstrass_psi W L z

private lemma weierstrass_p_except_zero_relation (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp [sub_eq_add_neg]

private lemma weierstrass_p_derivative_except_zero_relation (z : ℂ) :
    L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z + 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
  simpa using this

private lemma phi_eq_z2_times_normalized_p {z : ℂ} (hz : z ≠ 0) : weierstrass_phi W L z = z ^ 2 * weierstrass_p_normalized W L z := by
  rw [weierstrass_phi, weierstrass_p_except_zero_relation, weierstrass_p_normalized]
  field_simp
  ring

private lemma psi_eq_z3_times_normalized_deriv {z : ℂ} (hz : z ≠ 0) : weierstrass_psi W L z = z ^ 3 * weierstrass_zeta_normalized W L z := by
  rw [weierstrass_psi, phi_eq_z2_times_normalized_p W L hz, weierstrass_p_derivative_except_zero_relation, weierstrass_zeta_normalized]
  field_simp
  ring

private lemma sigma_one_at_zero : weierstrass_phi W L 0 = 1 := by simp [weierstrass_phi]

private lemma sigma_two_at_zero : weierstrass_psi W L 0 = -1 := by
  simp [weierstrass_psi, sigma_one_at_zero]

private lemma sigma_one_analytic_at_zero : AnalyticAt ℂ (weierstrass_phi W L) 0 := by
  have h := L.analyticAt_weierstrassPExcept 0
  unfold weierstrass_phi
  fun_prop

private lemma sigma_two_analytic_at_zero : AnalyticAt ℂ (weierstrass_psi W L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have h' := sigma_one_analytic_at_zero W L
  unfold weierstrass_psi
  fun_prop

private lemma zeta_one_analytic_at_zero : AnalyticAt ℂ (weierstrass_ode_num W L) 0 :=
  (analyticAt_id.mul (sigma_one_analytic_at_zero W L)).neg.div (sigma_two_analytic_at_zero W L)
    (by rw [sigma_two_at_zero]; norm_num)

private lemma zeta_two_analytic_at_zero : AnalyticAt ℂ (weierstrass_ode_denom W L) 0 :=
  (analyticAt_id.pow 3).neg.div (sigma_two_analytic_at_zero W L) (by rw [sigma_two_at_zero]; norm_num)

private lemma zeta_one_at_zero : weierstrass_ode_num W L 0 = 0 := by simp [weierstrass_ode_num]

private lemma zeta_two_at_zero : weierstrass_ode_denom W L 0 = 0 := by simp [weierstrass_ode_denom]

private lemma zeta_one_as_ratio_of_normalized_functions {z : ℂ} (hz : z ≠ 0) : weierstrass_ode_num W L z = -weierstrass_p_normalized W L z / weierstrass_zeta_normalized W L z := by
  rw [weierstrass_ode_num, phi_eq_z2_times_normalized_p W L hz, psi_eq_z3_times_normalized_deriv W L hz]
  calc -(z * (z ^ 2 * weierstrass_p_normalized W L z)) / (z ^ 3 * weierstrass_zeta_normalized W L z)
      = z ^ 3 * -weierstrass_p_normalized W L z / (z ^ 3 * weierstrass_zeta_normalized W L z) := by ring
    _ = -weierstrass_p_normalized W L z / weierstrass_zeta_normalized W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma zeta_two_equals_negative_reciprocal_of_normalized_zeta {z : ℂ} (hz : z ≠ 0) : weierstrass_ode_denom W L z = -1 / weierstrass_zeta_normalized W L z := by
  rw [weierstrass_ode_denom, psi_eq_z3_times_normalized_deriv W L hz]
  calc -z ^ 3 / (z ^ 3 * weierstrass_zeta_normalized W L z) = z ^ 3 * -1 / (z ^ 3 * weierstrass_zeta_normalized W L z) := by ring
    _ = -1 / weierstrass_zeta_normalized W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma weierstrass_cubic_relation (hW : period_pair_matches_invariants W L) {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrass_zeta_normalized W L z ^ 2 + W.a₁ * weierstrass_p_normalized W L z * weierstrass_zeta_normalized W L z + W.a₃ * weierstrass_zeta_normalized W L z =
      weierstrass_p_normalized W L z ^ 3 + W.a₂ * weierstrass_p_normalized W L z ^ 2 + W.a₄ * weierstrass_p_normalized W L z + W.a₆ := by
  have h := L.derivWeierstrassP_sq z hz
  rw [hW.1, hW.2] at h
  simp only [weierstrass_zeta_normalized, weierstrass_p_normalized, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  linear_combination (1 / 4 : ℂ) * h

end interval_difference_bound

section Derivative

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private lemma weierstrassP_has_deriv {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private lemma deriv_weierstrass_p_has_deriv {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma second_deriv_weierstrass_p_valuation_height_bounds_5_3 {z : ℂ} (hz : z ∉ L.lattice)
    (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun u => L.derivWeierstrassP u ^ 2 -
      (4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    rw [L.derivWeierstrassP_sq u hu]
    ring
  have hP := weierstrassP_has_deriv L hz
  have h1 := ((deriv_weierstrass_p_has_deriv L hz).pow 2).sub
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃)
  have h2 := (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq house_zero_eq_zero_house_function_and_theta_polynomials
  have h3 := h1.unique h2
  norm_num at h3
  have h4 : L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hD
  · linear_combination h / 2

private lemma zeta_addition_algebraic_identity (X Y D Q : ℂ) (hY : Y ≠ 0) (h_finite_union_decomp : Y = (D - W.a₁ * X - W.a₃) / 2)
    (hQ : Q = 6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    (-D * Y - -X * ((Q - W.a₁ * D) / 2)) / Y ^ 2 =
      1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2 := by
  have hD : D = 2 * Y + W.a₁ * X + W.a₃ := by linear_combination -2 * h_finite_union_decomp
  subst hD hQ
  have key : (-(2 * Y + W.a₁ * X + W.a₃) * Y - -X * ((6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24 -
      W.a₁ * (2 * Y + W.a₁ * X + W.a₃)) / 2)) / Y ^ 2 -
      (1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2) =
      -3 * (Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) /
        Y ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.b₄]
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, mul_zero, zero_div]

private lemma zeta_cubic_expansion (X Y : ℂ) (hY : Y ≠ 0)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    -1 / Y = (-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) + W.a₂ * (-X / Y) ^ 2 * (-1 / Y) +
      W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 + W.a₆ * (-1 / Y) ^ 3 := by
  have key : -1 / Y - ((-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) +
      W.a₂ * (-X / Y) ^ 2 * (-1 / Y) + W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 +
      W.a₆ * (-1 / Y) ^ 3) =
      -(Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) / Y ^ 3 := by
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, neg_zero, zero_div]

private lemma eventually_near_zero_not_lattice_and_nonvanishing : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    weierstrass_psi W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0 := by
  refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ from
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
    (((sigma_two_analytic_at_zero W L).continuousAt.eventually_ne (by rw [sigma_two_at_zero]; norm_num)).and ?_)
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have hc : ContinuousAt (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
    fun_prop
  exact hc.eventually_ne (by norm_num)

private lemma not_lattice_and_nonvanishing_at_point {z : ℂ} (hz : z ≠ 0) (hg : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    weierstrass_psi W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0) :
    z ∉ L.lattice ∧ weierstrass_zeta_normalized W L z ≠ 0 ∧ L.derivWeierstrassP z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun h => h1 ⟨h, hz⟩, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [psi_eq_z3_times_normalized_deriv W L hz, h, mul_zero]
  · rw [weierstrass_p_derivative_except_zero_relation, h]
    field_simp
    ring

private lemma approximate_chain_by_cofinal (hW : period_pair_matches_invariants W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    weierstrass_ode_denom W L z = weierstrass_ode_num W L z ^ 3 + W.a₁ * weierstrass_ode_num W L z * weierstrass_ode_denom W L z +
      W.a₂ * weierstrass_ode_num W L z ^ 2 * weierstrass_ode_denom W L z + W.a₃ * weierstrass_ode_denom W L z ^ 2 +
      W.a₄ * weierstrass_ode_num W L z * weierstrass_ode_denom W L z ^ 2 + W.a₆ * weierstrass_ode_denom W L z ^ 3 := by
  filter_upwards [eventually_near_zero_not_lattice_and_nonvanishing W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zeta_one_at_zero, zeta_two_at_zero]
  obtain ⟨z_not_in_lattice, hy, -⟩ := not_lattice_and_nonvanishing_at_point W L hz hg
  rw [zeta_one_as_ratio_of_normalized_functions W L hz, zeta_two_equals_negative_reciprocal_of_normalized_zeta W L hz]
  exact zeta_cubic_expansion W _ _ hy (weierstrass_cubic_relation W L hW z_not_in_lattice)

private lemma zeta_has_deriv_one_at_zero : HasDerivAt (weierstrass_ode_num W L) 1 0 := by
  have hX := (sigma_one_analytic_at_zero W L).differentiableAt.hasDerivAt
  have hY := (sigma_two_analytic_at_zero W L).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0 : ℂ)).mul hX).neg.div hY (by rw [sigma_two_at_zero]; norm_num)
  have e : weierstrass_ode_num W L = fun z => -(z * weierstrass_phi W L z) / weierstrass_psi W L z := rfl
  rw [e]
  convert h using 1
  simp [sigma_one_at_zero, sigma_two_at_zero]

private lemma zeta_deriv_formula_near_zero (hW : period_pair_matches_invariants W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasDerivAt (weierstrass_ode_num W L) (1 - W.a₁ * weierstrass_ode_num W L z - W.a₂ * weierstrass_ode_num W L z ^ 2 -
      2 * W.a₃ * weierstrass_ode_denom W L z - 2 * W.a₄ * weierstrass_ode_num W L z * weierstrass_ode_denom W L z -
      3 * W.a₆ * weierstrass_ode_denom W L z ^ 2) z := by
  filter_upwards [eventually_near_zero_not_lattice_and_nonvanishing W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [zeta_one_at_zero, zeta_two_at_zero] using zeta_has_deriv_one_at_zero W L
  obtain ⟨z_not_in_lattice, hy, hD⟩ := not_lattice_and_nonvanishing_at_point W L hz hg
  have hP := weierstrassP_has_deriv L z_not_in_lattice
  have hX : HasDerivAt (weierstrass_p_normalized W L) (L.derivWeierstrassP z) z := hP.sub_const _
  have hY : HasDerivAt (weierstrass_zeta_normalized W L)
      ((deriv L.derivWeierstrassP z - W.a₁ * L.derivWeierstrassP z) / 2) z :=
    (((deriv_weierstrass_p_has_deriv L z_not_in_lattice).sub (hX.const_mul W.a₁)).sub_const W.a₃).div_const 2
  have hq := hX.neg.div hY hy
  simp only [Pi.neg_apply] at hq
  have heq : (fun u => -weierstrass_p_normalized W L u / weierstrass_zeta_normalized W L u) =ᶠ[𝓝 z] weierstrass_ode_num W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds z_not_in_lattice] with u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
    rw [zeta_one_as_ratio_of_normalized_functions W L hu0]
  rw [zeta_one_as_ratio_of_normalized_functions W L hz, zeta_two_equals_negative_reciprocal_of_normalized_zeta W L hz]
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  refine zeta_addition_algebraic_identity W _ _ _ _ hy rfl ?_ (weierstrass_cubic_relation W L hW z_not_in_lattice)
  rw [second_deriv_weierstrass_p_valuation_height_bounds_5_3 L z_not_in_lattice hD, hW.1, weierstrass_p_normalized]
  ring

private lemma sigma_eq_auxiliary_near_zero : ∀ᶠ z in 𝓝 (0 : ℂ), weierstrass_ode_denom W L z = elliptic_differential W L z := by
  filter_upwards [eventually_near_zero_not_lattice_and_nonvanishing W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zeta_two_at_zero, elliptic_differential, L.lattice.zero_mem]
  obtain ⟨z_not_in_lattice, -, -⟩ := not_lattice_and_nonvanishing_at_point W L hz hg
  simp only [elliptic_differential, z_not_in_lattice, ↓reduceIte]
  rw [zeta_two_equals_negative_reciprocal_of_normalized_zeta W L hz, weierstrass_zeta_normalized, weierstrass_p_normalized, div_div_eq_mul_div]
  ring

end Derivative

theorem main_result_weierstrass_analytic_exponential : complex_analytic_exponential := by
  intro W L hW φ g phi_bound hg
  have sg : has_formal_power_series_at g φ := hg
  have h_mem_decomp : AnalyticAt ℂ g 0 := sg.has_formal_power_series_implies_analytic
  have hg0 : g 0 = 0 := by
    have hs := hasSum_single (f := fun n : ℕ => coeff n φ * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    rw [hg.self_of_nhds.unique hs]
    simpa [coeff_zero_eq_constantCoeff_apply] using phi_bound
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using h_mem_decomp.continuousAt.tendsto
  set t := weierstrass_ode_num W L ∘ g
  set w := weierstrass_ode_denom W L ∘ g
  have analytic_at_zero : AnalyticAt ℂ t 0 :=
    (show AnalyticAt ℂ (weierstrass_ode_num W L) (g 0) by rw [hg0]; exact zeta_one_analytic_at_zero W L).comp h_mem_decomp
  have h_analytic_at_zero : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (weierstrass_ode_denom W L) (g 0) by rw [hg0]; exact zeta_two_analytic_at_zero W L).comp h_mem_decomp
  have st := analytic_at_taylor_series analytic_at_zero
  have swap_flag := analytic_at_taylor_series h_analytic_at_zero
  set s_component := taylor_series_valuation_height_bounds_5 t
  set ws := taylor_series_valuation_height_bounds_5 w
  refine ⟨(s_component, ws), ?_, ?_, ?_⟩
  · unfold formal_group_curve_eq
    refine ⟨?_, ?_, ?_⟩
    · simp [s_component, taylor_series_constant_coeff, t, hg0, zeta_one_at_zero]
    · simp [ws, taylor_series_constant_coeff, w, hg0, zeta_two_at_zero]
    · have subtype_s_mem_T := (((((st.pow 3).add (((constant_has_formal_power_series W.a₁).mul st).mul swap_flag)).add
        (((constant_has_formal_power_series W.a₂).mul (st.pow 2)).mul swap_flag)).add ((constant_has_formal_power_series W.a₃).mul (swap_flag.pow 2))).add
        (((constant_has_formal_power_series W.a₄).mul st).mul (swap_flag.pow 2))).add ((constant_has_formal_power_series W.a₆).mul (swap_flag.pow 3))
      refine swap_flag.unique_2 (subtype_s_mem_T.congr ?_)
      filter_upwards [hgt.eventually (approximate_chain_by_cofinal W L hW)] with q hq
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
      exact hq.symm
  · unfold formal_group_derivative_condition
    refine ⟨phi_bound, ?_⟩
    have sU := (((((constant_has_formal_power_series 1).sub_2 ((constant_has_formal_power_series W.a₁).mul st)).sub_2
      ((constant_has_formal_power_series W.a₂).mul (st.pow 2))).sub_2
      (((constant_has_formal_power_series 2).mul (constant_has_formal_power_series W.a₃)).mul swap_flag)).sub_2
      ((((constant_has_formal_power_series 2).mul (constant_has_formal_power_series W.a₄)).mul st).mul swap_flag)).sub_2
      (((constant_has_formal_power_series 3).mul (constant_has_formal_power_series W.a₆)).mul (swap_flag.pow 2))
    have e := (st.analytic_at_deriv).unique_2 ((sg.analytic_at_deriv.mul sU).congr ?_)
    · rw [e, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 from map_ofNat C 2,
        show (C (3 : ℂ) : ℂ⟦X⟧) = 3 from map_ofNat C 3, map_one]
      rfl
    filter_upwards [hgt.eventually (zeta_deriv_formula_near_zero W L hW),
      h_mem_decomp.eventually_analyticAt] with q hT hgq
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
    rw [(hT.comp q hgq.differentiableAt.hasDerivAt).deriv]
    ring
  · exact swap_flag.congr (hgt.eventually (sigma_eq_auxiliary_near_zero W L))

end valuation_height_bounds_4
