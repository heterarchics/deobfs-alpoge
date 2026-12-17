module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

namespace sigma_four_converges_to_p_sq

open Filter Topology

theorem deriv_weierstrass_p_eq_6_sum_inv_pow_4 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.sumInvPow z 4 := by
  have h := Λ.deriv_derivWeierstrassPExcept_self z
  rwa [Λ.derivWeierstrassPExcept_of_notMem z hz] at h

theorem deriv_weierstrass_p_meromorphic_order_finite (Λ : PeriodPair) :
    meromorphicOrderAt Λ.derivWeierstrassP 0 ≠ ⊤ := by
  intro htop
  rw [meromorphicOrderAt_eq_top_iff] at htop
  set q : ℂ → ℂ := fun w => w ^ 3 * Λ.derivWeierstrassPExcept 0 w - 2 with hq
  have hcont : ContinuousAt q 0 :=
    (continuousAt_id.pow 3).mul (Λ.analyticAt_derivWeierstrassPExcept 0).continuousAt |>.sub
      continuousAt_const
  have hlim : Tendsto q (𝓝[≠] 0) (𝓝 (-2)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [hq] using this
  have house_zero_eq_zero_house_function_and_theta_polynomials : Tendsto q (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htop, self_mem_nhdsWithin] with w hw hw0
    have hw0 : w ≠ 0 := hw0
    have h_ih_result_3 := Λ.derivWeierstrassPExcept_def 0 w
    simp only [ZeroMemClass.coe_zero, sub_zero] at h_ih_result_3
    rw [hq]
    simp only
    rw [h_ih_result_3, hw]
    field_simp
    ring
  have := tendsto_nhds_unique hlim house_zero_eq_zero_house_function_and_theta_polynomials
  norm_num at this

theorem deriv_weierstrass_p_nonvanishing_eventually (Λ : PeriodPair) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, Λ.derivWeierstrassP w ≠ 0 := by
  have h_meromorphic_at : MeromorphicOn Λ.derivWeierstrassP Set.univ :=
    fun x _ => Λ.meromorphic_derivWeierstrassP x
  have kernel_nonzero : meromorphicOrderAt Λ.derivWeierstrassP z ≠ ⊤ :=
    h_meromorphic_at.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
      (Set.mem_univ z) (deriv_weierstrass_p_meromorphic_order_finite Λ)
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (Λ.meromorphic_derivWeierstrassP z)).1
    kernel_nonzero

theorem deriv_weierstrass_p_eq_6_p_sq_minus_g2_half (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice)
    (h0 : Λ.derivWeierstrassP z ≠ 0) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
    have hd := (Λ.differentiableOn_weierstrassP z hz).differentiableAt (hopen.mem_nhds hz)
    simpa using hd.hasDerivAt
  have hP' : HasDerivAt Λ.derivWeierstrassP (deriv Λ.derivWeierstrassP z) z :=
    ((Λ.differentiableOn_derivWeierstrassP z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hF := hP'.pow 2
  have hG := (((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂)).sub_const Λ.g₃
  have heq : (fun w => Λ.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
      fun w => 4 * Λ.weierstrassP w ^ 3 - Λ.g₂ * Λ.weierstrassP w - Λ.g₃ := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact Λ.derivWeierstrassP_sq w hw
  have huniq := (hF.congr_of_eventuallyEq heq.symm).unique hG
  simp only [Nat.cast_ofNat] at huniq
  have key : Λ.derivWeierstrassP z * (2 * (deriv Λ.derivWeierstrassP z -
      (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2))) = 0 := by
    linear_combination huniq
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h h0
  · have h2 := (mul_eq_zero.1 h).resolve_left two_ne_zero
    exact sub_eq_zero.1 h2

theorem weierstrassP_deriv_formula (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  set h : ℂ → ℂ := fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)
    with hh
  have hcont : ContinuousAt h z :=
    ((Λ.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt).sub
      (((Λ.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2).const_mul 6 |>.sub
        continuousAt_const)
  have house_zero_eq_zero_house_function_and_theta_polynomials : Tendsto h (𝓝[≠] z) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [deriv_weierstrass_p_nonvanishing_eventually Λ z,
      eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hz)] with w hw h_witness_11
    rw [hh]
    simp only
    rw [deriv_weierstrass_p_eq_6_p_sq_minus_g2_half Λ h_witness_11 hw, sub_self]
  have := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) house_zero_eq_zero_house_function_and_theta_polynomials
  exact sub_eq_zero.1 this

end sigma_four_converges_to_p_sq

theorem sigma_four_converges_to_p_sq_instance : sigma_four_converges_to_p_sq := by
  intro Λ z hz
  have h := (Λ.hasSum_sumInvPow z (r := 4) (by norm_num)).mul_left 6
  rw [← sigma_four_converges_to_p_sq.weierstrassP_deriv_formula Λ hz,
    sigma_four_converges_to_p_sq.deriv_weierstrass_p_eq_6_sum_inv_pow_4 Λ hz]
  convert h using 2 with ω
  ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
