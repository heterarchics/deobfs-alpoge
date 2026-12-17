import Proofs.fisher_metric_correction
import Proofs.torus_integral_analyticity

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem meromorphic_implies_analytic_spectral_sl2_analytic_3 : meromorphic_implies_analytic_spectral_sl2_analytic_2 := by
  intro n F _ _ _ f y h
  let e := (Module.finBasis ℂ F).equivFunL
  obtain ⟨D, hD, o, m⟩ := eventually_nhds_iff.1 h
  have a : AnalyticAt ℂ (fun x j => e (f x) j) y := AnalyticAt.pi fun j => torus_integral_analyticity.differentiable_on_implies_analytic_on (fun x => e (f x) j) D o
    (fun x k => (differentiableAt_pi.1 (e.differentiableAt.comp x (hD x k)) j).differentiableWithinAt) y m
  exact ((e.symm.toContinuousLinearMap.analyticAt _).comp a).congr (.of_forall fun x => e.symm_apply_apply (f x))

end ideal_saturation_main_theorems.spectral_sl2_analytic
