import Mathlib
import Proofs.analytic_germ_valuation
import Proofs.weierstrass_p_analytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.J.weierstrass_p_lattice_equality

open Filter Topology

noncomputable section

theorem analytic_ode_vanishing_weierstrass_p_lattice_equality {h H k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (hd : deriv h =ᶠ[𝓝 0] H) (modular_difference_expression_derivative : deriv H =ᶠ[𝓝 0] fun z => k z * h z)
    (h0 : h 0 = 0) (H0 : H 0 = 0) : h =ᶠ[𝓝 0] 0 := by
  have hH : AnalyticAt ℂ H 0 := hh.deriv.congr hd
  have one_le_I1 : analyticOrderAt H 0 + 1 = analyticOrderAt h 0 := by
    have := hh.analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at this
    rwa [analyticOrderAt_congr hd] at this
  have one_le_two_pow_nat : analyticOrderAt (fun z => k z * h z) 0 + 1 = analyticOrderAt H 0 := by
    have := hH.analyticOrderAt_deriv_add_one
    simp only [H0, sub_zero] at this
    rwa [analyticOrderAt_congr modular_difference_expression_derivative] at this
  have one_le_Co_choice_cardinality_bounds_2 : analyticOrderAt (fun z => k z * h z) 0 = analyticOrderAt k 0 + analyticOrderAt h 0 :=
    analyticOrderAt_mul hk hh
  suffices ht : analyticOrderAt h 0 = ⊤ from
    (analyticOrderAt_eq_top.mp ht).mono fun z hz => by simpa using hz
  by_contra kernel_nonzero
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp kernel_nonzero
  rw [← hn] at one_le_I1 one_le_Co_choice_cardinality_bounds_2
  rw [one_le_Co_choice_cardinality_bounds_2] at one_le_two_pow_nat
  rw [← one_le_two_pow_nat] at one_le_I1
  have key : ∀ m : ℕ∞, m + (n : ℕ∞) + 1 + 1 ≠ (n : ℕ∞) := by
    intro m
    induction m using ENat.recTopCoe with
    | top => simp
    | coe j =>
      intro he
      have coroot_commutes_with_other_e : j + n + 1 + 1 = n := by exact_mod_cast he
      omega
  exact key _ one_le_I1

theorem has_deriv_at_shift_weierstrass_p_lattice_equality {f : ℂ → ℂ} {f' z a : ℂ} (hf : HasDerivAt f f' (z + a)) :
    HasDerivAt (fun w => f (w + a)) f' z := by
  have := hf.comp z ((hasDerivAt_id' z).add_const a)
  rw [mul_one] at this
  exact this

theorem witt_vector_eval_as_aeval (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z + a ∉ L.lattice := by
  have ht : Tendsto (fun z : ℂ => z + a) (𝓝 0) (𝓝 a) := by
    have := (continuous_add_const a).tendsto (0 : ℂ)
    rwa [zero_add] at this
  exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds ha)

theorem weierstrass_p_local_equality (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) =ᶠ[𝓝 0] 0 := by
  have aeval_homogeneous_scaling_independence_valuation := (witt_vector_eval_as_aeval L ha).and (witt_vector_eval_as_aeval L' ha')
  have analytic_weierstrass_p : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + a)) 0 :=
    (L.analyticOnNhd_weierstrassP a ha).comp_of_eq (f := fun z : ℂ => z + a) (by fun_prop) (by simp)
  have polarization_j_conjugation : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L' (z + a')) 0 :=
    (L'.analyticOnNhd_weierstrassP a' ha').comp_of_eq (f := fun z : ℂ => z + a') (by fun_prop)
      (by simp)
  refine analytic_ode_vanishing_weierstrass_p_lattice_equality (H := fun z => PeriodPair.derivWeierstrassP L (z + a) -
      PeriodPair.derivWeierstrassP L' (z + a'))
    (k := fun z => 6 * (PeriodPair.weierstrassP L (z + a) + PeriodPair.weierstrassP L' (z + a')))
    (analytic_weierstrass_p.sub polarization_j_conjugation) (analyticAt_const.mul (analytic_weierstrass_p.add polarization_j_conjugation)) ?_ ?_ ?_ ?_
  · exact aeval_homogeneous_scaling_independence_valuation.mono fun z hz => ((has_deriv_at_shift_weierstrass_p_lattice_equality (elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.weierstrass_p_has_derivative L hz.1)).sub
      (has_deriv_at_shift_weierstrass_p_lattice_equality (elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.weierstrass_p_has_derivative L' hz.2))).deriv
  · refine aeval_homogeneous_scaling_independence_valuation.mono fun z hz => ?_
    refine ((has_deriv_at_shift_weierstrass_p_lattice_equality (elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.deriv_weierstrassP_has_derivative L hz.1)).sub
      (has_deriv_at_shift_weierstrass_p_lattice_equality (elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.deriv_weierstrassP_has_derivative L' hz.2))).deriv.trans ?_
    beta_reduce
    rw [hg]
    ring
  · simp [hP]
  · simp [hD]

theorem step_fun_eq_some_iff (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a') := by
  set O : Set ℂ := {z | z + a ∉ L.lattice ∧ z + a' ∉ L'.lattice} with h_def_open_set
  have valuation_char : Oᶜ.Countable := by
    have hsub : Oᶜ ⊆ (fun w => w - a) '' (L.lattice : Set ℂ) ∪
        (fun w => w - a') '' (L'.lattice : Set ℂ) := by
      intro z hz
      simp only [h_def_open_set, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z + a, hz, by ring⟩
      · exact Or.inr ⟨z + a', hz, by ring⟩
    exact (((elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.lattice_countable_weierstrass_p_analytic_properties L).image _).union
      ((elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.lattice_countable_weierstrass_p_analytic_properties L').image _)).mono hsub
  have hO : IsPreconnected O := elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.co_countable_implies_preconnected valuation_char
  have han : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) O := by
    intro z hz
    exact ((L.analyticOnNhd_weierstrassP _ hz.1).comp_of_eq (f := fun w : ℂ => w + a)
      (by fun_prop) rfl).sub
      ((L'.analyticOnNhd_weierstrassP _ hz.2).comp_of_eq (f := fun w : ℂ => w + a') (by fun_prop) rfl)
  have h0 : (0 : ℂ) ∈ O := ⟨by simpa using ha, by simpa using ha'⟩
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hO h0
    (weierstrass_p_local_equality L L' hg ha ha' hP hD)
  intro z hz hz'
  have := heq ⟨hz, hz'⟩
  simpa [sub_eq_zero] using this

theorem lattice_shift_membership (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a'))
    {l : ℂ} (hl : l ∈ L.lattice) : l - a + a' ∈ L'.lattice := by
  by_contra hc
  have hG : AnalyticAt ℂ (fun w => PeriodPair.weierstrassP L' (w + (l - a + a'))) 0 :=
    (L'.analyticOnNhd_weierstrassP _ hc).comp_of_eq (f := fun w : ℂ => w + (l - a + a'))
      (by fun_prop) (by simp)
  refine elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.weierstrassP_not_analytic_at_zero L hG ?_
  have e2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w + (l - a + a') ∉ L'.lattice :=
    nhdsWithin_le_nhds (witt_vector_eval_as_aeval L' hc)
  filter_upwards [elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.lattice_discrete_at_zero_weierstrass_p_analytic_properties L, e2] with w hw1 exists_lift_with_decomposition
  have coordinate_satisfies_H : (w + l - a) + a ∉ L.lattice := by
    rw [show w + l - a + a = w + l by ring, elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.lattice_translation_membership L hl]
    exact hw1
  have hz2 : (w + l - a) + a' ∉ L'.lattice := by
    rw [show w + l - a + a' = w + (l - a + a') by ring]
    exact exists_lift_with_decomposition
  have := hF _ coordinate_satisfies_H hz2
  rw [show w + l - a + a = w + l by ring, elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.weierstrassP_periodic_weierstrass_p_analytic_properties L w hl,
    show w + l - a + a' = w + (l - a + a') by ring] at this
  exact this

theorem lattice_inclusion (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a')) :
    L.lattice ≤ L'.lattice := by
  intro l hl
  have h1 := lattice_shift_membership L L' a a' hF hl
  have h2 := lattice_shift_membership L L' a a' hF (zero_mem L.lattice)
  have h3 := sub_mem h1 h2
  rwa [show l - a + a' - (0 - a + a') = l by ring] at h3

theorem period_pair_determined_by_invariants_weierstrass_p_lattice_equality : abc_analytic_foundation.P.period_pair_determined_by_invariants_analytic_germ_lattice_correspondence := by
  intro L L' h2 h3
  obtain ⟨a, ha⟩ :=
    elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.countable_set_has_complement_element (elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.lattice_countable_weierstrass_p_analytic_properties L)
  have hE : elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L' 0 = elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L 0 := by
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, h2, h3]
  have hns : (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L' 0).toAffine.Nonsingular (elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization L 0 a)
      (elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L a) := by
    rw [hE]
    exact elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.addition_formula_nonsingular L 0 ha
  obtain ⟨a', ha'⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.weierstrass_sigma_surjective L' 0 (.some _ _ hns)
  have not_in_lattice_2 : a' ∉ L'.lattice := by
    intro hm
    rw [elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.addition_formula_lattice_case L' 0 hm] at ha'
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns ha'.symm
  rw [elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.addition_formula_some_case L' 0 not_in_lattice_2] at ha'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at ha'
  obtain ⟨hx, hy⟩ := ha'
  simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization] at hx hy
  have hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a' := by
    linear_combination -hx
  have hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a' := by
    linear_combination -2 * hy
  have hF := step_fun_eq_some_iff L L' h2 ha not_in_lattice_2 hP hD
  have hF' : ∀ z, z + a' ∉ L'.lattice → z + a ∉ L.lattice →
      PeriodPair.weierstrassP L' (z + a') = PeriodPair.weierstrassP L (z + a) :=
    fun z h1 h2 => (hF z h2 h1).symm
  exact le_antisymm (lattice_inclusion L L' a a' hF) (lattice_inclusion L' L a' a hF')

end

end abc_analytic_foundation.J.weierstrass_p_lattice_equality

namespace abc_analytic_foundation.J

theorem period_pair_determined_by_invariants_instance : abc_analytic_foundation.P.period_pair_determined_by_invariants_analytic_germ_lattice_correspondence := weierstrass_p_lattice_equality.period_pair_determined_by_invariants_weierstrass_p_lattice_equality

end abc_analytic_foundation.J
