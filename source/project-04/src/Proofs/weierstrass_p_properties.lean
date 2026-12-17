module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_p_properties

open PeriodPair Filter Topology

variable (L : PeriodPair)

theorem lattice_complement_preconnected_weierstrass_p_properties : IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  have hc : (L.lattice : Set ℂ).Countable := by
    have : (L.lattice : Set ℂ) = Set.range (fun p : ℤ × ℤ => ((L.latticeEquivProd.symm p : L.lattice) : ℂ)) := by
      ext z
      constructor
      · intro hz
        exact ⟨L.latticeEquivProd ⟨z, hz⟩, by simp⟩
      · rintro ⟨p, rfl⟩
        exact (L.latticeEquivProd.symm p).2
    rw [this]
    exact Set.countable_range _
  exact (hc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

theorem weierstrass_p_not_locally_constant (c : ℂ) : ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z = c := by
  intro h
  have ha : ContinuousAt (fun z => z ^ 2 * (c - L.weierstrassPExcept 0 z)) 0 :=
    (continuousAt_id.pow 2).mul (continuousAt_const.sub (L.analyticAt_weierstrassPExcept 0).continuousAt)
  have h0 : Tendsto (fun z => z ^ 2 * (c - L.weierstrassPExcept 0 z)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using ha.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z => z ^ 2 * (c - L.weierstrassPExcept 0 z)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with z hz norm_nonneg_z
    have := L.weierstrassPExcept_def (0 : L.lattice) z
    simp only [ZeroMemClass.coe_zero, sub_zero] at this
    have h_z_ne_zero_2 : z ≠ 0 := norm_nonneg_z
    rw [this, hz]
    field_simp
    ring
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

theorem weierstrass_p_not_globally_constant (c : ℂ) : ¬ ∀ z ∉ L.lattice, L.weierstrassP z = c := by
  intro h
  apply weierstrass_p_not_locally_constant L c
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with z hz norm_nonneg_z
  exact h z (fun hl => hz ⟨hl, norm_nonneg_z⟩)

theorem weierstrassP_deriv_formula (x : ℂ) (hx : x ∉ L.lattice) :
    deriv L.derivWeierstrassP x = 6 * L.weierstrassP x ^ 2 - L.g₂ / 2 := by
  have hU : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : AnalyticOnNhd ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP
  have hP' : AnalyticOnNhd ℂ L.derivWeierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_derivWeierstrassP
  have key : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP z *
      (deriv L.derivWeierstrassP z - (6 * L.weierstrassP z ^ 2 - L.g₂ / 2)) = 0 := by
    intro z hz
    have hd' := (hP' z hz).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun w => L.derivWeierstrassP w * L.derivWeierstrassP w)
        (2 * L.derivWeierstrassP z * deriv L.derivWeierstrassP z) z := by
      convert hd'.mul hd' using 1
      ring
    have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
      simpa using (hP z hz).differentiableAt.hasDerivAt
    have h2 : HasDerivAt
        (fun w => 4 * (L.weierstrassP w * (L.weierstrassP w * L.weierstrassP w)) - L.g₂ * L.weierstrassP w - L.g₃)
        ((12 * L.weierstrassP z ^ 2 - L.g₂) * L.derivWeierstrassP z) z := by
      have := (((hd.mul (hd.mul hd)).const_mul 4).sub (hd.const_mul L.g₂)).sub_const L.g₃
      convert this using 1
      simp only [Pi.mul_apply]
      ring
    have heq : (fun w => L.derivWeierstrassP w * L.derivWeierstrassP w) =ᶠ[𝓝 z]
        (fun w => 4 * (L.weierstrassP w * (L.weierstrassP w * L.weierstrassP w)) - L.g₂ * L.weierstrassP w - L.g₃) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have := L.derivWeierstrassP_sq w hw
      linear_combination this
    have := (h1.congr_of_eventuallyEq heq.symm).unique h2
    linear_combination this / 2
  rcases hP'.eq_zero_or_eq_zero_of_mul_eq_zero
      ((hP'.deriv).sub ((analyticOnNhd_const.mul (hP.pow 2)).sub analyticOnNhd_const)) key
      (lattice_complement_preconnected_weierstrass_p_properties L) with h | h
  · exfalso
    have hdiff : DifferentiableOn ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ :=
      hP.differentiableOn
    have homogeneous_poly_deriv_at_zero : Set.EqOn (deriv L.weierstrassP) 0 (L.lattice : Set ℂ)ᶜ := by
      intro z hz
      simpa using h z hz
    have hw : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
    exact weierstrass_p_not_globally_constant L (L.weierstrassP (L.ω₁ / 2)) fun z hz =>
      hU.is_const_of_deriv_eq_zero (lattice_complement_preconnected_weierstrass_p_properties L) hdiff homogeneous_poly_deriv_at_zero hz hw
  · exact sub_eq_zero.mp (h x hx)

theorem deriv_weierstrass_p_vanishes_at_half_lattice {ω : ℂ} (hω : ω ∈ L.lattice) : L.derivWeierstrassP (ω / 2) = 0 := by
  have h1 := L.derivWeierstrassP_neg (ω / 2)
  have h2 := L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩
  have h3 : ω / 2 - ω = -(ω / 2) := by ring
  simp only [h3] at h2
  rw [h2] at h1
  linear_combination h1 / 2

theorem weierstrass_ode_nonvanishing_at_half_lattice {a : ℂ} (ha : a ∉ L.lattice) (h_abs_bound_2 : 2 * a ∈ L.lattice) :
    6 * L.weierstrassP a ^ 2 - L.g₂ / 2 ≠ 0 := by
  intro hQ
  have hU : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : AnalyticOnNhd ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP
  set e := L.weierstrassP a with he
  set g : ℂ → ℂ := fun z => L.weierstrassP z - e with hg
  have hgU : AnalyticOnNhd ℂ g (L.lattice : Set ℂ)ᶜ := hP.sub analyticOnNhd_const
  have hga : AnalyticAt ℂ g a := hgU a ha
  have main_theorem_assembly_3 : deriv g = L.derivWeierstrassP := by
    funext z
    simp [hg]
  have hpa : L.derivWeierstrassP a = 0 := by
    have := deriv_weierstrass_p_vanishes_at_half_lattice L h_abs_bound_2
    rwa [mul_div_cancel_left₀ a two_ne_zero] at this
  have homogeneous_poly_deriv_at_zero : ∀ n, iteratedDeriv n g a = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [hg, he]
      | 1 => simp [iteratedDeriv_one, main_theorem_assembly_3, hpa]
      | n + 2 =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have heq : deriv (deriv g) =ᶠ[𝓝 a] fun z => g z * (6 * g z + 12 * e) := by
          rw [main_theorem_assembly_3]
          filter_upwards [hU.mem_nhds ha] with z hz
          rw [weierstrassP_deriv_formula L z hz]
          simp only [hg]
          linear_combination hQ
        have h_linear_map_3 : AnalyticAt ℂ (fun z => 6 * g z + 12 * e) a :=
          (analyticAt_const.mul hga).add analyticAt_const
        rw [heq.iteratedDeriv_eq, iteratedDeriv_fun_mul (f := g) (g := fun z => 6 * g z + 12 * e)
          hga.contDiffAt h_linear_map_3.contDiffAt]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [ih i (by simp at hi; omega)]
        simp
  have htop : analyticOrderAt g a = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hga).mpr fun i _ => homogeneous_poly_deriv_at_zero i
  have house_zero_eq_zero_house_function_and_theta_polynomials := hgU.eqOn_zero_of_preconnected_of_eventuallyEq_zero (lattice_complement_preconnected_weierstrass_p_properties L) ha
    (analyticOrderAt_eq_top.mp htop)
  exact weierstrass_p_not_globally_constant L e fun z hz => sub_eq_zero.mp (house_zero_eq_zero_house_function_and_theta_polynomials hz)

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_p_properties
