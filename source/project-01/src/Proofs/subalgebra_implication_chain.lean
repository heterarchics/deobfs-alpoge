import Proofs.irreducibility_framework
import Proofs.integral_closure_derivations

set_option autoImplicit false

theorem ideal_saturation_main_theorems.chain_of_six_implications : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → ideal_saturation_main_theorems.irreducibility_data → ideal_saturation_main_theorems.discrete_val_ring_membership → ideal_saturation_main_theorems.noetherian_property_ideal_saturation_main_theorems → ideal_saturation_main_theorems.derivation_preserves_integral → ideal_saturation_main_theorems.structure_differentiable_at_zero := by
  intro _ _ ha fn pointwise_eq_of_set_family k L _ _ _ _ B _ fg σ _ _ D m g hD hg
  refine ideal_saturation_main_theorems.integral_closure_and_derivations.c_prime_is_valid B fg (fn k L B fg) g fun _ _ _ => ha (integralClosure B L) L g fun O adjugate_times_eval h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨adjugate_times_eval, (ideal_saturation_main_theorems.integral_closure_and_derivations.implies_loc B 0 (fun _ _ => isIntegral_zero) O h).1⟩
  have j : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D u ∈ O := by
    rw [transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (ideal_saturation_main_theorems.integral_closure_and_derivations.implies_loc B (D (τ i)) (pointwise_eq_of_set_family k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))
