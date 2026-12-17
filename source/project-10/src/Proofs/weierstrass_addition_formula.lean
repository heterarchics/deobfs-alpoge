module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology
open scoped PeriodPair

variable {L : PeriodPair}

private noncomputable def elliptic_auxiliary_function (L : PeriodPair) (c u : ℂ) : ℂ :=
  weierstrass_addition_slope L u (c - u) ^ 2 / 4 - ℘[L] u - ℘[L] (c - u)

private lemma elliptic_auxiliary_has_zero_derivative (hD : weierstrass_derivatives_exist) {c u : ℂ} (hu : u ∉ L.lattice)
    (hcu : c - u ∉ L.lattice) (kernel_nonzero : ℘[L] u ≠ ℘[L] (c - u)) :
    HasDerivAt (elliptic_auxiliary_function L c) 0 u := by
  obtain ⟨hp₁, hq₁⟩ := hD L u hu
  obtain ⟨hp₂, hq₂⟩ := hD L (c - u) hcu
  have hsub : HasDerivAt (fun v ↦ c - v) (-1) u := by simpa using (hasDerivAt_id u).const_sub c
  have hx := sub_ne_zero.2 kernel_nonzero
  have h := ((((hq₁.sub (hq₂.comp u hsub)).div (hp₁.sub (hp₂.comp u hsub)) hx).pow 2).div_const
    4).sub hp₁ |>.sub (hp₂.comp u hsub)
  convert h using 1
  · ext v
    simp [elliptic_auxiliary_function, weierstrass_addition_slope]
  have r₁ := L.derivWeierstrassP_sq u hu
  have r₂ := L.derivWeierstrassP_sq (c - u) hcu
  simp only [Pi.sub_apply, Pi.div_apply, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  linear_combination 2 * (℘'[L] u - ℘'[L] (c - u)) * (r₁ - r₂)

private lemma lattice_countable_valuation_height_bounds_5_4 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  Set.to_countable _

private lemma good_set_open_preconnected (hF : weierstrass_p_surjectivity_and_fiber_structure) (hD : weierstrass_derivatives_exist)
    {c : ℂ} (hc : c ∉ L.lattice) :
    IsOpen {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} ∧
      IsPreconnected {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} := by
  set U := {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)}
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  constructor
  · refine isOpen_iff_mem_nhds.2 fun u ⟨hu, hcu, kernel_nonzero⟩ ↦ ?_
    have hsub : ContinuousAt (fun v ↦ c - v) u := by fun_prop
    have hcont : ContinuousAt (fun v ↦ ℘[L] v - ℘[L] (c - v)) u :=
      (hD L u hu).1.continuousAt.sub ((hD L (c - u) hcu).1.continuousAt.comp hsub)
    filter_upwards [hopen.mem_nhds hu, hsub.preimage_mem_nhds (hopen.mem_nhds hcu),
      hcont.eventually_ne (sub_ne_zero.2 kernel_nonzero)] with v boolean_component_weight h_s_c_ne_zero hne'
    exact ⟨boolean_component_weight, h_s_c_ne_zero, sub_ne_zero.1 hne'⟩
  · have h_factorization_4 : (Uᶜ).Countable := by
      refine (((lattice_countable_valuation_height_bounds_5_4 L).union ((lattice_countable_valuation_height_bounds_5_4 L).image (c - ·))).union
        ((lattice_countable_valuation_height_bounds_5_4 L).image fun l ↦ (c + l) / 2)).mono fun u hu ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not, U] at hu
      by_cases hu₁ : u ∈ L.lattice
      · exact Or.inl (Or.inl hu₁)
      by_cases hu₂ : c - u ∈ L.lattice
      · exact Or.inl (Or.inr ⟨c - u, hu₂, by ring⟩)
      rcases (hF L).2 u hu₁ (c - u) hu₂ (hu hu₁ hu₂) with h | h
      · exact Or.inr ⟨u - (c - u), h, by ring⟩
      · exact absurd (by simpa using h) hc
    simpa using (h_factorization_4.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isConnected.isPreconnected

private lemma elliptic_auxiliary_limit_at_zero (hD : weierstrass_derivatives_exist) (hP : weierstrass_laar_limits) {c : ℂ}
    (hc : c ∉ L.lattice) :
    (∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)) ∧
      Tendsto (elliptic_auxiliary_function L c) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
  obtain ⟨hA, hB⟩ := hP L
  have hu : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcu : Tendsto (fun u ↦ c - u) (𝓝[≠] 0) (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hu
  have hx₂ := (hD L c hc).1.continuousAt.tendsto.comp hcu
  have hy₂ := (hD L c hc).2.continuousAt.tendsto.comp hcu
  have hden : Tendsto (fun u ↦ u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hA.sub ((hu.pow 2).mul hx₂)
  have hnum : Tendsto (fun u ↦ (u ^ 2 * ℘[L] u) ^ 2 * ℘[L] (c - u)
      + u ^ 2 * (u ^ 2 * ℘[L] u) * ℘[L] (c - u) ^ 2
      - L.g₂ / 4 * (u ^ 2 * (u ^ 2 * ℘[L] u) + u ^ 4 * ℘[L] (c - u)) - L.g₃ * u ^ 4 / 2
      - u * (u ^ 3 * ℘'[L] u) * ℘'[L] (c - u) / 2) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
    simpa using (((((hA.pow 2).mul hx₂).add (((hu.pow 2).mul hA).mul (hx₂.pow 2))).sub
      ((tendsto_const_nhds (x := L.g₂ / 4)).mul (((hu.pow 2).mul hA).add ((hu.pow 4).mul hx₂)))).sub
      (((tendsto_const_nhds (x := L.g₃)).mul (hu.pow 4)).div_const 2)).sub
      (((hu.mul hB).mul hy₂).div_const 2)
  have hU : ∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧
      u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u) ≠ 0 := by
    have h₀ : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with u hu h_u0_le_u
      exact fun h ↦ h_u0_le_u (by simpa [h] using hu)
    filter_upwards [h₀, hcu (L.isClosed_lattice.isOpen_compl.mem_nhds hc),
      hden.eventually_ne one_ne_zero] with u h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  refine ⟨hU.mono fun u ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun h ↦ h₃ (by rw [h]; ring)⟩, ?_⟩
  refine (show Tendsto _ _ (𝓝 (℘[L] c)) by simpa using hnum.div (hden.pow 2) (by simp)).congr' ?_
  filter_upwards [hU, self_mem_nhdsWithin] with u ⟨h₁, h₂, h₃⟩ (h_u0_le_u : u ≠ 0)
  have hx : ℘[L] u - ℘[L] (c - u) ≠ 0 := fun h ↦ h₃ (by rw [← mul_sub, h, mul_zero])
  have r₁ := L.derivWeierstrassP_sq u h₁
  have r₂ := L.derivWeierstrassP_sq (c - u) h₂
  simp only [elliptic_auxiliary_function, weierstrass_addition_slope, Pi.div_apply]
  field_simp
  linear_combination -2 * (r₁ + r₂)

theorem weierstrass_addition_formula_result : addition_formula_implication := by
  intro hF hD hP L z w hz hw kernel_nonzero
  have hc : z + w ∉ L.lattice := fun h ↦ kernel_nonzero <| by
    rw [show w = -z + (z + w) by ring, show -z + (z + w) = -z + (⟨z + w, h⟩ : L.lattice) from rfl,
      PeriodPair.weierstrassP_add_coe, PeriodPair.weierstrassP_neg]
  obtain ⟨hopen, hconn⟩ := good_set_open_preconnected hF hD hc
  obtain ⟨homogeneous_form_eval_diophantine_approximation_main_2, hlim⟩ := elliptic_auxiliary_limit_at_zero hD hP hc
  have h_mem_u : z ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (z + w - u)} := by
    simpa using ⟨hz, hw, kernel_nonzero⟩
  have hderiv (v : ℂ) (boolean_component_weight : v ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧
      ℘[L] u ≠ ℘[L] (z + w - u)}) : HasDerivAt (elliptic_auxiliary_function L (z + w)) 0 v :=
    elliptic_auxiliary_has_zero_derivative hD boolean_component_weight.1 boolean_component_weight.2.1 boolean_component_weight.2.2
  have hconst : Tendsto (elliptic_auxiliary_function L (z + w)) (𝓝[≠] 0) (𝓝 (elliptic_auxiliary_function L (z + w) z)) :=
    tendsto_const_nhds.congr' <| homogeneous_form_eval_diophantine_approximation_main_2.mono fun u hu ↦ hopen.is_const_of_deriv_eq_zero hconn
      (fun v boolean_component_weight ↦ (hderiv v boolean_component_weight).differentiableAt.differentiableWithinAt)
      (fun v boolean_component_weight ↦ (hderiv v boolean_component_weight).deriv) h_mem_u hu
  simpa [elliptic_auxiliary_function] using tendsto_nhds_unique hlim hconst

end valuation_height_bounds_4
