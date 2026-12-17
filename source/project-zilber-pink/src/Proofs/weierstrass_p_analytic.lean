import Mathlib
import Proofs.weierstrass_curve_parametrization_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties

open Filter Topology

noncomputable section


theorem lattice_countable_weierstrass_p_analytic_properties (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem complement_of_countable_preconnected_weierstrass_p_analytic_properties {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem analytic_nonvanishing_dense_weierstrass_p_analytic_properties {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_point_map_additive : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) h_point_map_additive
  · exact h

theorem analytic_zeros_countable {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_point_map_additive : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := analytic_nonvanishing_dense_weierstrass_p_analytic_properties hc hF hp h_point_map_additive hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_z_eq
  by_contra kernel_nonzero
  exact hz kernel_nonzero h_z_eq.2

theorem constant_periodic_entire_function (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem weierstrassP_shift_formula (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem weierstrassP_periodic_weierstrass_p_analytic_properties (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem deriv_weierstrassP_periodic (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem weierstrassP_surjective (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with g_def
  have hdiff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hQ : AnalyticAt ℂ (L.weierstrassPExcept z) z := L.analyticAt_weierstrassPExcept z
      have hA : AnalyticAt ℂ (fun u => (u - z) ^ 2 /
          (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0))) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with u hu
      by_cases u_ne_zero_3 : u = z
      · subst u_ne_zero_3; simp [g_def, hz]
      · have m_log_q_le_k : u ∉ L.lattice := fun h => hu ⟨h, u_ne_zero_3⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr u_ne_zero_3
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [weierstrassP_shift_formula L hz u]
          field_simp
          ring
        simp only [g_def, m_log_q_le_k, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [g_def, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [g_def, hmem, weierstrassP_periodic_weierstrass_p_analytic_properties L z hl]
  have h1 := constant_periodic_entire_function L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [g_def, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem weierstrassP_not_analytic_at_zero (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem lattice_discrete_at_zero_weierstrass_p_analytic_properties (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem weierstrassP_nonconstant (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply weierstrassP_not_analytic_at_zero L (analyticAt_const (v := a))
  filter_upwards [lattice_discrete_at_zero_weierstrass_p_analytic_properties L] with z hz
  exact h z hz

theorem deriv_weierstrassP_nonzero (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := complement_of_countable_preconnected_weierstrass_p_analytic_properties (lattice_countable_weierstrass_p_analytic_properties L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, kernel_nonzero⟩ := weierstrassP_nonconstant L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact kernel_nonzero (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem weierstrass_p_has_derivative (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem weierstrassP_differential_equation (L : PeriodPair) {v : ℂ} (boolean_component_weight : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds boolean_component_weight] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem deriv_weierstrassP_has_derivative (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) u := by
  have hA : AnalyticAt ℂ (PeriodPair.derivWeierstrassP L) u :=
    L.analyticOnNhd_derivWeierstrassP u hu
  suffices hs : deriv (PeriodPair.derivWeierstrassP L) u =
      6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 by
    rw [← hs]; exact hA.differentiableAt.hasDerivAt
  have key : ∀ v, v ∉ L.lattice → PeriodPair.derivWeierstrassP L v ≠ 0 →
      deriv (PeriodPair.derivWeierstrassP L) v =
        6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2 := by
    intro v boolean_component_weight kernel_nonzero
    have hD := (L.analyticOnNhd_derivWeierstrassP v boolean_component_weight).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := weierstrass_p_has_derivative L boolean_component_weight
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (weierstrassP_differential_equation L boolean_component_weight))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero kernel_nonzero)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := deriv_weierstrassP_nonzero L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := complement_of_countable_preconnected_weierstrass_p_analytic_properties (lattice_countable_weierstrass_p_analytic_properties L)
  have hiso := analytic_nonvanishing_dense_weierstrass_p_analytic_properties hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v boolean_component_weight h_val_psi_iff
    rw [key v h_val_psi_iff boolean_component_weight, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun v boolean_component_weight => boolean_component_weight.symm))
  exact sub_eq_zero.mp this

theorem continuous_nonzero_set_is_open {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem co_countable_implies_preconnected {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using complement_of_countable_preconnected_weierstrass_p_analytic_properties h

theorem co_countable_implies_nonempty {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem lattice_translation_membership (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem omega1_nonzero_weierstrass_p_analytic_properties (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem omega1_omega2_independent (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem weierstrass_p_deriv_zero_implies_not_g2 (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have h_basis_4 := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at h_basis_4
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination h_basis_4 + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := complement_of_countable_preconnected_weierstrass_p_analytic_properties (lattice_countable_weierstrass_p_analytic_properties L)
  have hVopen : IsOpen V := by
    have h_comap_over := continuous_nonzero_set_is_open hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := continuous_nonzero_set_is_open h_comap_over (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, eval_cone_eq_one⟩ := deriv_weierstrassP_nonzero L
    obtain ⟨p2, hp2, weierstrass_p_nonconst⟩ := weierstrassP_nonconstant L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := analytic_zeros_countable hc L.analyticOnNhd_derivWeierstrassP hp1 eval_cone_eq_one
    have c2 := analytic_zeros_countable hc hA2 hp2 (sub_ne_zero.mpr weierstrass_p_nonconst)
    refine ((lattice_countable_weierstrass_p_analytic_properties L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases z_not_in_lattice : z ∈ L.lattice
    · exact Or.inl z_not_in_lattice
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨z_not_in_lattice, hD0⟩
      · right
        refine ⟨z_not_in_lattice, ?_⟩
        by_contra hPa
        exact hz ⟨z_not_in_lattice, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have h_preconnected : IsPreconnected V := co_countable_implies_preconnected hVc
  obtain ⟨p, hp⟩ := co_countable_implies_nonempty hVc
  have h_lattice_translation : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((lattice_translation_membership L hl).mp e), ?_, ?_⟩
    · rw [deriv_weierstrassP_periodic L z hl]; exact hz.2.1
    · rw [weierstrassP_periodic_weierstrass_p_analytic_properties L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have periodic_on_lattice : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [weierstrassP_periodic_weierstrass_p_analytic_properties L z hl, deriv_weierstrassP_periodic L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have kernel_nonzero : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have homogeneous_poly_deriv_at_zero : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have kernel_nonzero : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero kernel_nonzero
    have h1 := (deriv_weierstrassP_has_derivative L hz.1).div (((weierstrass_p_has_derivative L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have kernel_nonzero : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have h_diff_5 : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero kernel_nonzero)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((homogeneous_poly_deriv_at_zero z hz).inv h_diff_5).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have inv_h_plus_id_diff : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have house_zero_eq_zero_house_function_and_theta_polynomials : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := h_lattice_translation p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero h_preconnected inv_h_plus_id_diff house_zero_eq_zero_house_function_and_theta_polynomials hp1 hp
    simp only [periodic_on_lattice p L.ω₁ L.ω₁_mem_lattice] at e
    exact omega1_nonzero_weierstrass_p_analytic_properties L (by linear_combination e)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 * a) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      linear_combination -hs / 3
    have hwit : ∀ z ∈ V, ∀ t : ℂ, t ^ 2 = s ^ 2 → h z = t → False := by
      intro z hz t ht e
      have e2 := hsq z hz
      rw [e, ht] at e2
      exact hz.2.2 (by linear_combination -e2 + hs)
    have h_aeval_eq_10 : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (homogeneous_poly_deriv_at_zero z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have kernel_nonzero : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((h_aeval_eq_10 z hz).sub_const s).div ((h_aeval_eq_10 z hz).add_const s) kernel_nonzero).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have inv_h_plus_id_diff : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have house_zero_eq_zero_house_function_and_theta_polynomials : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have intertwining_structured_decomposition_partition_3 : p + l ∈ V := h_lattice_translation p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero h_preconnected inv_h_plus_id_diff house_zero_eq_zero_house_function_and_theta_polynomials intertwining_structured_decomposition_partition_3 hp
      simp only [periodic_on_lattice p l hl] at e
      have zero_character_bounded_denominator : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have g_inverse_lipschitz : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp g_inverse_lipschitz with eventually_property_c_at_top | eventually_property_c_at_top
      · exact absurd eventually_property_c_at_top (mul_ne_zero zero_character_bounded_denominator (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp eventually_property_c_at_top
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨shift_two, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (shift_two : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have bounded_height_and_index_main_implication : -(2 * s) * ((shift_two : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (shift_two : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp bounded_height_and_index_main_implication).resolve_left h2s
    obtain ⟨_, omega_independence⟩ := omega1_omega2_independent L hrel
    have nonzero_weight_existence_main_implication_chains_2 : -(2 * s) * L.ω₁ = 0 := by rw [hn1, omega_independence]; simp
    rcases mul_eq_zero.mp nonzero_weight_existence_main_implication_chains_2 with h_weight_2 | h_weight_2
    · exact h2s h_weight_2
    · exact omega1_nonzero_weierstrass_p_analytic_properties L h_weight_2

theorem addition_formula_nonsingular (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c).toAffine.Nonsingular (elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c z) (elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have h_basis_4 := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization]
    linear_combination (1 / 4) * h_basis_4
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := weierstrass_p_deriv_zero_implies_not_g2 L hz hd
      intro e
      apply hns
      simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization] at e
      linear_combination e

theorem addition_formula_some_case (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z = .some _ _ (addition_formula_nonsingular L c hz) := by
  unfold elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point
  rw [dif_pos ⟨hz, addition_formula_nonsingular L c hz⟩]

theorem addition_formula_lattice_case (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z = 0 := by
  unfold elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point
  rw [dif_neg (fun h => h.1 hz)]

theorem weierstrass_p_decomposition (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [weierstrassP_shift_formula L (Submodule.zero_mem _) z]
  simp

theorem deriv_weierstrass_p_decomposition (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem has_deriv_at_weierstrass_p_shift (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (weierstrass_p_has_derivative L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem has_deriv_at_deriv_weierstrass_p_shift (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (deriv_weierstrassP_has_derivative L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def addition_formula_domain (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def addition_formula_slope (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem lattice_shift_countable_weierstrass_p_analytic_properties (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((lattice_countable_weierstrass_p_analytic_properties L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem non_lattice_complement_open (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem non_lattice_complement_countable (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((lattice_countable_weierstrass_p_analytic_properties L).union (lattice_shift_countable_weierstrass_p_analytic_properties L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem weierstrassP_shift_analytic (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem derivWeierstrassP_shift_analytic (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem weierstrassP_pole_set_isOpen (L : PeriodPair) (w : ℂ) : IsOpen (addition_formula_domain L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (weierstrassP_shift_analytic L hz.2).continuousAt).continuousWithinAt
  have := continuous_nonzero_set_is_open (non_lattice_complement_open L w) hF 0
  convert this using 1
  ext z
  simp [addition_formula_domain, sub_eq_zero, and_assoc]

theorem weierstrassP_pole_set_complement_countable (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (addition_formula_domain L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    co_countable_implies_preconnected (non_lattice_complement_countable L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (weierstrassP_shift_analytic L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply weierstrassP_not_analytic_at_zero L (weierstrassP_shift_analytic L hw0)
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [lattice_discrete_at_zero_weierstrass_p_analytic_properties L, mem_nhdsWithin_of_mem_nhds homogeneous_form_eval_diophantine_approximation_main_2] with t main_hypothesis_bundle_instance height_of_pair_u_one
    exact sub_eq_zero.mp (hcon t ⟨main_hypothesis_bundle_instance, height_of_pair_u_one⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := analytic_zeros_countable hpc hA hp hpne
  refine ((non_lattice_complement_countable L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem nhds_within_pole_set_neBot (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[addition_formula_domain L w] (0:ℂ)).NeBot := by
  have hd : Dense (addition_formula_domain L w) := by simpa using (weierstrassP_pole_set_complement_countable L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem nhds_within_pole_set_le_punctured_nhds (L : PeriodPair) (w : ℂ) : 𝓝[addition_formula_domain L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem hasDerivAt_2 (L : PeriodPair) {w z : ℂ} (hz : z ∈ addition_formula_domain L w) :
    HasDerivAt (addition_formula_slope L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have kernel_nonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) kernel_nonzero
  have h1 := ((deriv_weierstrassP_has_derivative L hz.1).sub (has_deriv_at_deriv_weierstrass_p_shift L hz.2.1)).div
    (((weierstrass_p_has_derivative L hz.1).sub (has_deriv_at_weierstrass_p_shift L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem deriv_identity (L : PeriodPair) {w z : ℂ} (hz : z ∈ addition_formula_domain L w) :
    2 * addition_formula_slope L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have kernel_nonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold addition_formula_slope
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero kernel_nonzero)

theorem solve_m_from_pole_data (z m q r p2 d2 valuation_subring_compatibility_p_adic_valuation_galois_3 h_structure : ℂ) (norm_nonneg_z : z ≠ 0) (kernel_nonzero : valuation_subring_compatibility_p_adic_valuation_galois_3 - p2 ≠ 0)
    (hPz : valuation_subring_compatibility_p_adic_valuation_galois_3 = q + 1 / z ^ 2) (hDz : h_structure = r - 2 / z ^ 3) (hl : 2 * m * (valuation_subring_compatibility_p_adic_valuation_galois_3 - p2) = h_structure - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * valuation_subring_compatibility_p_adic_valuation_galois_3 = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 norm_nonneg_z)]
  have valuation_descend : z ^ 3 * h_structure = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 norm_nonneg_z)]
  have pairing_eval : 1 + z ^ 2 * (q - p2) = z ^ 2 * (valuation_subring_compatibility_p_adic_valuation_galois_3 - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [pairing_eval]; exact mul_ne_zero (pow_ne_zero 2 norm_nonneg_z) kernel_nonzero
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * valuation_descend
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero norm_nonneg_z hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem m_squared_minus_c_expansion (c z m q r p2 d2 valuation_subring_compatibility_p_adic_valuation_galois_3 h_structure : ℂ) (norm_nonneg_z : z ≠ 0) (kernel_nonzero : valuation_subring_compatibility_p_adic_valuation_galois_3 - p2 ≠ 0)
    (hPz : valuation_subring_compatibility_p_adic_valuation_galois_3 = q + 1 / z ^ 2) (hDz : h_structure = r - 2 / z ^ 3) (hl : 2 * m * (valuation_subring_compatibility_p_adic_valuation_galois_3 - p2) = h_structure - d2) :
    m ^ 2 - c - (valuation_subring_compatibility_p_adic_valuation_galois_3 - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := solve_m_from_pole_data z m q r p2 d2 valuation_subring_compatibility_p_adic_valuation_galois_3 h_structure norm_nonneg_z kernel_nonzero hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem linear_term_expansion (c z m q r p2 d2 valuation_subring_compatibility_p_adic_valuation_galois_3 h_structure product_dimension_structure : ℂ) (norm_nonneg_z : z ≠ 0) (kernel_nonzero : valuation_subring_compatibility_p_adic_valuation_galois_3 - p2 ≠ 0)
    (hPz : valuation_subring_compatibility_p_adic_valuation_galois_3 = q + 1 / z ^ 2) (hDz : h_structure = r - 2 / z ^ 3) (hl : 2 * m * (valuation_subring_compatibility_p_adic_valuation_galois_3 - p2) = h_structure - d2) :
    -(h_structure / 2 + m * ((product_dimension_structure - c / 3) - (valuation_subring_compatibility_p_adic_valuation_galois_3 - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (product_dimension_structure - q) -
        ((product_dimension_structure - p2) / z + z * (product_dimension_structure - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := solve_m_from_pole_data z m q r p2 d2 valuation_subring_compatibility_p_adic_valuation_galois_3 h_structure norm_nonneg_z kernel_nonzero hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem continuousAt_tendsto_nhdsWithin {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem rational_expression_continuousAt_zero (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have one_minus_eps_commutes_with_ad := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_transform_set_2 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (weierstrassP_shift_analytic L hw0).continuousAt
  have hdc_2 := (derivWeierstrassP_shift_analytic L hw0).continuousAt
  have h_denom_witness : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul h_transform_set_2).div_const 2).add one_minus_eps_commutes_with_ad).sub
    ((continuousAt_id.mul hdc_2).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (one_minus_eps_commutes_with_ad.sub hPc))) h_denom_witness

theorem weierstrassP_triple_identity (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ addition_formula_domain L w, addition_formula_slope L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => addition_formula_slope L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have h_deriv_continuous : ∀ z ∈ addition_formula_domain L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((hasDerivAt_2 L hz).fun_pow 2).sub_const c).sub
      ((weierstrass_p_has_derivative L hz.1).sub_const (c / 3))).sub
        ((has_deriv_at_weierstrass_p_shift L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := deriv_identity L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (weierstrassP_pole_set_isOpen L w).exists_is_const_of_deriv_eq_zero
    (co_countable_implies_preconnected (weierstrassP_pole_set_complement_countable L hw))
    (fun z hz => (h_deriv_continuous z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_deriv_continuous z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have one_minus_eps_commutes_with_ad := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (weierstrassP_shift_analytic L hw0).continuousAt
  obtain ⟨nu, norm_sq_eq_4⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have nu_continuous_at_zero : ContinuousAt nu 0 := by rw [norm_sq_eq_4]; exact rational_expression_continuousAt_zero L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have h_special_derivation : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul nu_continuous_at_zero).add ((continuousAt_id.pow 2).mul (nu_continuous_at_zero.pow 2))).sub
      continuousAt_const).sub (one_minus_eps_commutes_with_ad.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have h_e_eq_zero : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, norm_sq_eq_4]
    simp
    try ring
  have h_eval_ne_prob : ∀ z ∈ addition_formula_domain L w, X z = E z := by
    intro z hz
    have norm_nonneg_z : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, norm_sq_eq_4]
    exact m_squared_minus_c_expansion c z (addition_formula_slope L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) norm_nonneg_z
      (sub_ne_zero.mpr hz.2.2) (weierstrass_p_decomposition L z) (deriv_weierstrass_p_decomposition L z) (deriv_identity L hz)
  have := nhds_within_pole_set_neBot L hw
  have h1 : Tendsto E (𝓝[addition_formula_domain L w] 0) (𝓝 (E 0)) := continuousAt_tendsto_nhdsWithin h_special_derivation
  have h2 : Tendsto E (𝓝[addition_formula_domain L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_eval_ne_prob z hz, hK z hz])
  have h_box_count_ineq : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, h_e_eq_zero]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans h_box_count_ineq

theorem weierstrassP_deriv_linear_identity (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ addition_formula_domain L w, -(PeriodPair.derivWeierstrassP L z / 2 + addition_formula_slope L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      addition_formula_slope L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have h_diff_at_9 : ∀ z ∈ addition_formula_domain L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((deriv_weierstrassP_has_derivative L hz.1).div_const 2).add ((hasDerivAt_2 L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((weierstrass_p_has_derivative L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := deriv_identity L hz
    have maps_to_approx := weierstrassP_triple_identity L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have kernel_nonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) kernel_nonzero)
    linear_combination (-(2 * addition_formula_slope L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * maps_to_approx
  obtain ⟨K, hK⟩ := (weierstrassP_pole_set_isOpen L w).exists_is_const_of_deriv_eq_zero
    (co_countable_implies_preconnected (weierstrassP_pole_set_complement_countable L hw))
    (fun z hz => (h_diff_at_9 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_diff_at_9 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have one_minus_eps_commutes_with_ad := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_transform_set_2 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (weierstrassP_shift_analytic L hw0).continuousAt
  have hdc_2 := (derivWeierstrassP_shift_analytic L hw0).continuousAt
  obtain ⟨nu, norm_sq_eq_4⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have nu_continuous_at_zero : ContinuousAt nu 0 := by rw [norm_sq_eq_4]; exact rational_expression_continuousAt_zero L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have h_winding_integral : ∀ z ∈ addition_formula_domain L w, Y z = E z := by
    intro z hz
    have norm_nonneg_z : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, norm_sq_eq_4]
    exact linear_term_expansion c z (addition_formula_slope L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) norm_nonneg_z
      (sub_ne_zero.mpr hz.2.2) (weierstrass_p_decomposition L z) (deriv_weierstrass_p_decomposition L z) (deriv_identity L hz)
  have := nhds_within_pole_set_neBot L hw
  have hg0 := has_deriv_at_weierstrass_p_shift L (w := w) (z := 0) hw0
  have group_action_jet_smoothness := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[addition_formula_domain L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := group_action_jet_smoothness.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (nhds_within_pole_set_le_punctured_nhds L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[addition_formula_domain L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have scaled_x_squared := continuousAt_tendsto_nhdsWithin (s := addition_formula_domain L w) one_minus_eps_commutes_with_ad
  have int_to_real_matrix := continuousAt_tendsto_nhdsWithin (s := addition_formula_domain L w) h_transform_set_2
  have eval_zero_iff := continuousAt_tendsto_nhdsWithin (s := addition_formula_domain L w) hPc
  have cubic_expansion_param := continuousAt_tendsto_nhdsWithin (s := addition_formula_domain L w) hdc_2
  have mk_indexed_function := continuousAt_tendsto_nhdsWithin (s := addition_formula_domain L w) nu_continuous_at_zero
  have exists_niilpotent_element_with_eigenvalue_condition : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[addition_formula_domain L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have h_tendsto_10 := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (scaled_x_squared.sub eval_zero_iff))
  have h_denom_witness : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((int_to_real_matrix.div_const 2).add ((tid.mul mk_indexed_function).mul (exists_niilpotent_element_with_eigenvalue_condition.sub scaled_x_squared))).sub
    (((hS.add ((tid.mul (exists_niilpotent_element_with_eigenvalue_condition.sub scaled_x_squared)).mul (scaled_x_squared.sub eval_zero_iff))).add ((int_to_real_matrix.sub cubic_expansion_param).div_const 2)).div
      h_tendsto_10 h_denom_witness))).neg
  have h2 : Tendsto E (𝓝[addition_formula_domain L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_winding_integral z hz, hK z hz])
  rw [hE] at h2
  have boolean_component_weight := tendsto_nhds_unique h2 hlim
  have h_box_count_ineq : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [boolean_component_weight]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans h_box_count_ineq

theorem countable_set_has_complement_element {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := co_countable_implies_nonempty (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem affine_point_eq_of_coords_eq {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem weierstrass_sigma_add_sub (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ addition_formula_domain L w) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z + elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (w - z) =
      elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) w := by
  have hX := weierstrassP_triple_identity L c hw z hz
  have hY := weierstrassP_deriv_linear_identity L c hw z hz
  rw [addition_formula_some_case L c hz.1, addition_formula_some_case L c hz.2.1, addition_formula_some_case L c hw]
  have kernel_nonzero : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c z ≠ elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c (w - z) := by
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization]
    intro e
    exact kernel_nonzero (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have group_action_jet_smoothness : (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c).toAffine.slope (elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c z) (elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c (w - z))
      (elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L z) (elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L (w - z)) = addition_formula_slope L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c z - elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold addition_formula_slope
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero kernel_nonzero)]
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [group_action_jet_smoothness]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization,
      elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization]
    linear_combination hY - addition_formula_slope L w z * hX

theorem weierstrass_sigma_periodic_weierstrass_p_analytic_properties (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (z + l) =
      elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [addition_formula_lattice_case L c hz, addition_formula_lattice_case L c (L.lattice.add_mem hz hl)]
  · have h_eval_vanishes : z + l ∉ L.lattice := fun h => hz ((lattice_translation_membership L hl).mp h)
    rw [addition_formula_some_case L c hz, addition_formula_some_case L c h_eval_vanishes]
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization, weierstrassP_periodic_weierstrass_p_analytic_properties L z hl, deriv_weierstrassP_periodic L z hl]

theorem weierstrass_sigma_neg (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (-z) =
      -elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [addition_formula_some_case L c hnz, addition_formula_some_case L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization,
    WeierstrassCurve.Affine.negY, elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem weierstrass_sigma_add_sub_general (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z + elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (w - z) =
      elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [addition_formula_lattice_case L c hz, zero_add, sub_eq_add_neg, weierstrass_sigma_periodic_weierstrass_p_analytic_properties L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [addition_formula_lattice_case L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, weierstrass_sigma_periodic_weierstrass_p_analytic_properties L c w (L.lattice.neg_mem hwz)]
  have germ_valuation_axioms := weierstrassP_pole_set_complement_countable L hwz
  have h_lattice_countable : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((lattice_countable_weierstrass_p_analytic_properties L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have h_set_def : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := weierstrassP_nonconstant L (PeriodPair.weierstrassP L z)
    exact analytic_zeros_countable (complement_of_countable_preconnected_weierstrass_p_analytic_properties (lattice_countable_weierstrass_p_analytic_properties L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have general_block_matrix : {t : ℂ | z + t ∈ (addition_formula_domain L w)ᶜ}.Countable := by
    refine ((weierstrassP_pole_set_complement_countable L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := countable_set_has_complement_element
    (((germ_valuation_axioms.union (lattice_countable_weierstrass_p_analytic_properties L)).union (h_lattice_countable.union h_set_def)).union general_block_matrix)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := weierstrass_sigma_add_sub L c hwz h1
  have g2 : z ∈ addition_formula_domain L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have eta2_over_eta3_cubed := weierstrass_sigma_add_sub L c hw h5
  have analytic_zeta_polynomial_dependence_result := weierstrass_sigma_add_sub L c h3 g2
  rw [show z + t - z = t by ring] at analytic_zeta_polynomial_dependence_result
  rw [show w - (z + t) = w - z - t by ring] at eta2_over_eta3_cubed
  rw [← g1, ← add_assoc, analytic_zeta_polynomial_dependence_result, eta2_over_eta3_cubed]

theorem weierstrass_sigma_additive (L : PeriodPair) (c a b : ℂ) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (a + b) =
      elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) a + elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [addition_formula_lattice_case L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [addition_formula_lattice_case L c ha, addition_formula_lattice_case L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, weierstrass_sigma_periodic_weierstrass_p_analytic_properties L c (-a) hab,     weierstrass_sigma_neg L c ha, add_neg_cancel]
  · have := weierstrass_sigma_add_sub_general L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem weierstrass_sigma_eq_zero_iff_lattice (L : PeriodPair) (c z : ℂ) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, addition_formula_lattice_case L c⟩
  by_contra hz
  rw [addition_formula_some_case L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem weierstrass_sigma_surjective (L : PeriodPair) (c : ℂ) :
    Function.Surjective (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L c (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, y0_in_domain_X, h0⟩
  · exact ⟨0, addition_formula_lattice_case L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := weierstrassP_surjective L (x0 + c / 3)
    have hx : elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L c z = x0 := by simp [elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, hPz]
    have e1 := (addition_formula_nonsingular L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization] at e1 e0
    have hy : (elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L z - y0_in_domain_X) * (elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L z + y0_in_domain_X) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [addition_formula_some_case L c hz]
      exact affine_point_eq_of_coords_eq hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [weierstrass_sigma_neg L c hz, addition_formula_some_case L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine affine_point_eq_of_coords_eq hx ?_
      simp only [WeierstrassCurve.Affine.negY, elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization]
      linear_combination -h

theorem weierstrass_p_injective_mod_lattice_weierstrass_p_analytic_properties (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L 0 (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L 0) a =
      elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L 0 (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L 0) b := by
    rw [addition_formula_some_case L 0 ha, addition_formula_some_case L 0 hb]
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization, hP, hD]
  have h1 := weierstrass_sigma_additive L 0 a (-b)
  rw [weierstrass_sigma_neg L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (weierstrass_sigma_eq_zero_iff_lattice L 0 (a - b)).mp h1

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem weierstrass_sigma_theorem_1 : elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_p_injective_mod_lattice_weierstrass_curve_parametrization := fun L a b ha hb hP hD =>
  weierstrass_p_analytic_properties.weierstrass_p_injective_mod_lattice_weierstrass_p_analytic_properties L a b ha hb hP hD

theorem weierstrass_sigma_theorem_2 : elliptic_torsion_conjecture.weierstrass_period_bounds.U.parametrization_addition_formula := fun L c w z hw => weierstrass_p_analytic_properties.weierstrass_sigma_add_sub_general L c w z hw

theorem weierstrass_sigma_theorem_3 : elliptic_torsion_conjecture.weierstrass_period_bounds.U.parametrization_additive := fun L c a b => weierstrass_p_analytic_properties.weierstrass_sigma_additive L c a b

theorem weierstrass_sigma_theorem_4 : elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_p_surjective_weierstrass_curve_parametrization := fun L x0 => weierstrass_p_analytic_properties.weierstrassP_surjective L x0

theorem matrix_inverse_and_det_derivative_formula_holds : elliptic_torsion_conjecture.weierstrass_period_bounds.U.derivation_integrality := fun L c =>
  ⟨weierstrass_p_analytic_properties.weierstrass_sigma_additive L c, weierstrass_p_analytic_properties.weierstrass_sigma_eq_zero_iff_lattice L c, weierstrass_p_analytic_properties.weierstrass_sigma_surjective L c⟩

end elliptic_torsion_conjecture.weierstrass_period_bounds
