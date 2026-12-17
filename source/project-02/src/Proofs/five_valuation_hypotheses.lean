import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem five_hypotheses_to_opaque : five_hypotheses_to_infinitely_many_valuations := by
  intro morphism_evaluation_at_points hM hA hC hR k F _ _ _ hK
  obtain ⟨x, hx, -⟩ := hK.finite_type_integral_finitely_generated
  have hnc : ∀ c d : k, x - algebraMap k F c ≠ algebraMap k F d := by
    intro c d h
    apply hx
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← map_add]
    exact isAlgebraic_algebraMap _
  choose f hf using fun c : k => morphism_evaluation_at_points k F (x - algebraMap k F c) (hnc c)
  haveI := hK.h_alg_closed
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := hf c
    have h2 := hf c'
    rw [h] at h1
    have g1 : (f c').upper_tail_sup 1 (x - algebraMap k F c) := Or.inr (by omega)
    have g2 : (f c').upper_tail_sup 1 (x - algebraMap k F c') := Or.inr (by omega)
    have galois_factor_multiplicative := (f c').val_sub_valuation_algebraic_properties_3 hM hA g1 g2
    have e : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
      rw [map_sub]; ring
    rw [e] at galois_factor_multiplicative
    exact (sub_eq_zero.mp ((f c').valuation_algebra_map_one_iff_zero hC galois_factor_multiplicative)).symm
  exact Infinite.of_injective f hinj

end bounded_height_framework.reduced_basis_valuation
