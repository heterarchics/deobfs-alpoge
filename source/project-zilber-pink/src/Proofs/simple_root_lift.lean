import Mathlib
import Proofs.analytic_germ_valuation
import Proofs.germ_ring_structure

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace abc_analytic_foundation.P.germ_ring_structure

open abc_analytic_foundation.P

theorem smul_right_invertible {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem simple_root_lift_germ_ring_structure (F : Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2) (y0_in_domain_X : ℂ) (hF : (F.map ev).rootMultiplicity y0_in_domain_X = 1) :
    ∃ y : main_hypotheses_bundle_automorphic_transfer_framework_2, ev y = y0_in_domain_X ∧ F.IsRoot y := by
  set p := F.map ev with poly_map_exists
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have bounded_integral_power_and_root : p.IsRoot y0_in_domain_X := (rootMultiplicity_pos hp0).mp (by omega)
  have homogeneous_poly_deriv_at_zero : (derivative p).eval y0_in_domain_X ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨bounded_integral_power_and_root, h⟩
    omega
  choose g hg squared_polynomial_bound using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with h_zero_2
  have w_analytic_at : AnalyticAt ℂ G (0, y0_in_domain_X) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), y0_in_domain_X))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), y0_in_domain_X) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have coeff_eval_eq : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have boolean_component_weight : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : main_hypotheses_bundle_automorphic_transfer_framework_2) : germ_at_zero) := rfl
    rw [boolean_component_weight, ← squared_polynomial_bound j]
    rfl
  have h_min_spec : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, coeff_eval_eq j]
  have h_log_height_bound_11 : HasFDerivAt G (fderiv ℂ G (0, y0_in_domain_X)) (0, y0_in_domain_X) := w_analytic_at.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, y0_in_domain_X) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) y0_in_domain_X :=
    h_log_height_bound_11.comp y0_in_domain_X (hasFDerivAt_prodMk_right (0 : ℂ) y0_in_domain_X)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval y0_in_domain_X)) y0_in_domain_X := by
    have h_sum_elim_eq : (fun y => G (0, y)) = fun y => p.eval y := funext h_min_spec
    rw [h_sum_elim_eq]
    exact (p.hasDerivAt y0_in_domain_X).hasFDerivAt
  have hinv : (fderiv ℂ G (0, y0_in_domain_X) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact smul_right_invertible homogeneous_poly_deriv_at_zero
  have hc : ContDiffAt ℂ ω G (0, y0_in_domain_X) := w_analytic_at.contDiffAt
  have sum_of_coefficients : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction sum_of_coefficients hinv
  have analytic_at_zero : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction sum_of_coefficients hinv).analyticAt
  have psi_zero_eq : ψ 0 = y0_in_domain_X := hc.implicitFunction_apply_self sum_of_coefficients hinv
  have eventually_eq_at_zero : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, y0_in_domain_X) :=
    hc.eventually_apply_implicitFunction sum_of_coefficients hinv
  have h_last_component_5 : G (0, y0_in_domain_X) = 0 := by rw [h_min_spec]; exact bounded_integral_power_and_root
  refine ⟨mk ψ analytic_at_zero, psi_zero_eq, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : germ_at_zero) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_eq_at_zero] with x hx
    rw [hx, h_last_component_5]
  have exp_nilpotent_intertiner : ((fun x => G (x, ψ x) : ℂ → ℂ) : germ_at_zero) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : germ_at_zero) * ((ψ : ℂ → ℂ) : germ_at_zero) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : germ_at_zero) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : germ_at_zero)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ analytic_at_zero) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show main_hypotheses_bundle_automorphic_transfer_framework_2.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ analytic_at_zero ^ j) = main_hypotheses_bundle_automorphic_transfer_framework_2.subtype 0
  rw [map_sum, map_zero, ← key, exp_nilpotent_intertiner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, squared_polynomial_bound j]
  rfl

end abc_analytic_foundation.P.germ_ring_structure

namespace abc_analytic_foundation.P

theorem polynomial_q_identity : poly_q := germ_ring_structure.simple_root_lift_germ_ring_structure

end abc_analytic_foundation.P
