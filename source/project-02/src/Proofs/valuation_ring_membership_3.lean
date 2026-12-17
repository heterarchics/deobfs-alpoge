import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem main_result_102 : three_hypotheses_imply_valuation_ring_membership := by
  intro hM hA hC k F _ _ _ _ E f
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact Or.inl rfl
    | add x y _ _ hx hy => intro P; exact hA k F P _ x y (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      rw [Algebra.smul_def]
      by_cases hc : c = 0
      · left; simp [hc]
      · rcases hx P with h | h
        · left; simp [h]
        · right; rw [P.valuation_algebra_map_smul hM hC hc]; exact h
  · intro h
    exact Submodule.subset_span h

end bounded_height_framework.reduced_basis_valuation
