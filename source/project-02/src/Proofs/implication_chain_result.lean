import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem implication_chain_10_result : transcendence_basis_and_approximation_implies_wronskian_decomposition := by
  intro hdiff hchain L K _ _ _ _ E p m τ g S hτ hreg
  obtain ⟨t, c, z, hc, hz, hω⟩ := hreg
  choose j h_nilpotent hjm using fun a e => hchain L K E p τ (z a e) hτ
  obtain ⟨norm_quotient_bound, hD0⟩ := (hdiff L E p).1 τ hτ.1
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (hdiff L E p).2.2 m norm_quotient_bound
  have exists_orthogonal_nilpotent_element : reindexed_matrix_det norm_quotient_bound τ = 1 := by
    unfold reindexed_matrix_det
    rw [show (Matrix.of fun a i => norm_quotient_bound a (τ i)) = 1 from by
      ext a i; simp [hD0, Matrix.one_apply]]
    exact Matrix.det_one
  have hT : ev (PiTensorProduct.tprod E fun _ : Fin m => kaehler_differential_wedge L p τ) = 1 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2 (fun _ => τ)]; simp [exists_orthogonal_nilpotent_element]
  have hza : ∀ a, ev (PiTensorProduct.tprod E fun e => kaehler_differential_wedge L p (z a e)) = ∏ e, j a e := by
    intro a
    rw [show (fun e => kaehler_differential_wedge L p (z a e)) = fun e => j a e • kaehler_differential_wedge L p τ from funext (h_nilpotent a),
      MultilinearMap.map_smul_univ, map_smul, hT, smul_eq_mul, mul_one]
  have key : g = ∑ a, c a * ∏ e, j a e := by
    have h := congrArg ev hω
    simp only [omega_tprod, map_smul, map_sum, hT, hza, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨t, c, z, hc, hz, fun D => ?_⟩
  have key_coeq := congrArg (fun x : E => (x : K)) key
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_prod] at key_coeq
  simp only [hjm, Finset.prod_mul_distrib]
  rw [key_coeq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end bounded_height_framework.height_valuation_transfer
