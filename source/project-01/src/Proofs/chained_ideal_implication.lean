import Proofs.irreducibility_framework
import Proofs.derivation_integral_bounds
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology MvPolynomial

namespace ideal_saturation_main_theorems

theorem chained_implication_ideal_saturation_main_theorems_2 : auxiliary_data_spectral_sl2_analytic → holomorphic_polynomial_eval → multivariate_ideal_membership → transcendence_basis_derivation_identity → root_separation_integral_bounds := by
  intro _ change_of_variables_partition null coeff_lift_surjective k L ι _ _ _ _ _ _ B _ z D g fg tb du m_theorem
  by_cases g_at_base : g = 0
  · exact ⟨0, fun V Θ _ => by simp [g_at_base]⟩
  obtain ⟨Δ, q, m, u, a, R, delta_ne_zero, cd, fr⟩ := coeff_lift_surjective k L ι B z D g fg tb du m_theorem g_at_base
  refine derivation_and_integral_bounds.from_avg z g (aeval z Δ) u a R (fun w => eval w (map (algebraMap k ℂ) Δ)) (fun φ => ?_) (fun W U => change_of_variables_partition ι W U _ m) (fun U => null ι U _ fun e =>
    delta_ne_zero (map_injective _ (algebraMap k ℂ).injective (e.trans (map_zero _).symm))) cd fr
  exact (eval_map _ _ _).trans (comp_aeval_apply z φ Δ).symm

end ideal_saturation_main_theorems
