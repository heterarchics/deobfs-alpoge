import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem main_result_22 : five_hypotheses_imply_valuation_ring_characterization := by
  intro morphism_evaluation_at_points hM hA hC hR k F _ _ _ _ a ha
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  have ha0 : a ≠ 0 := fun h => kernel_nonzero 0 (by simp [h])
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply kernel_nonzero c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨P, hP⟩ := morphism_evaluation_at_points k F a⁻¹ hinv
  rw [P.valuation_inv_negates hM ha0] at hP
  have := (ha P).resolve_left ha0
  omega

end bounded_height_framework.reduced_basis_valuation
