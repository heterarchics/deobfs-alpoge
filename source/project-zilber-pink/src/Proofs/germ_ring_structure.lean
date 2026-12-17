import Mathlib
import Proofs.analytic_germ_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace abc_analytic_foundation.P.germ_ring_structure

open abc_analytic_foundation.P

theorem germ_pow_mul_exponent (e e' : ℕ+) (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : sc_implies e (sc_implies e' f) = sc_implies (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : germ_at_zero) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : germ_at_zero)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem analytic_nonvanishing_near_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : main_hypotheses_bundle_automorphic_transfer_framework_2 := ⟨(h : germ_at_zero), h, hh, rfl⟩

theorem germ_is_unit_if_nonzero_at_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : germ_at_zero) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : germ_at_zero)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [analytic_nonvanishing_near_zero hh h0] with z hz
  simp [hz]

theorem conditional_polynomial_piece (f : main_hypotheses_bundle_automorphic_transfer_framework_2) (hf : f ≠ 0) : ∃ (k : ℕ) (u : main_hypotheses_bundle_automorphic_transfer_framework_2), IsUnit u ∧ f = identity_germ ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases add_order_eq_n_2 : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp add_order_eq_n_2))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp add_order_eq_n_2
    refine ⟨n, mk h hh, germ_is_unit_if_nonzero_at_zero hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : germ_at_zero) = ((fun t : ℂ => t : ℂ → ℂ) : germ_at_zero) ^ n * (h : germ_at_zero)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem unit_germ_is_exp_of_germ (u : main_hypotheses_bundle_automorphic_transfer_framework_2) (hu : IsUnit u) : ∃ g : main_hypotheses_bundle_automorphic_transfer_framework_2, (u : germ_at_zero) = Germ.map Complex.exp (g : germ_at_zero) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : germ_at_zero) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : germ_at_zero)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [analytic_nonvanishing_near_zero hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance germ_nontrivial : Nontrivial main_hypotheses_bundle_automorphic_transfer_framework_2 := ⟨⟨identity_germ, 0, identity_germ_ne_zero_analytic_germ_lattice_correspondence⟩⟩

instance germ_no_zero_divisors : NoZeroDivisors main_hypotheses_bundle_automorphic_transfer_framework_2 := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : germ_at_zero) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : germ_at_zero) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, coordinate_satisfies_H, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero coordinate_satisfies_H hz2 hz3

end abc_analytic_foundation.P.germ_ring_structure

namespace abc_analytic_foundation.P

theorem poly_p_germ_ring_instance : poly_p :=
  ⟨germ_ring_structure.germ_pow_mul_exponent, germ_ring_structure.conditional_polynomial_piece, germ_ring_structure.unit_germ_is_exp_of_germ,
    NoZeroDivisors.to_isDomain main_hypotheses_bundle_automorphic_transfer_framework_2⟩

end abc_analytic_foundation.P
