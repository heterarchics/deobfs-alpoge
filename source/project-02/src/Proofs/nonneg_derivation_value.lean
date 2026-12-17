import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem divisor_data.derivation_nonneg {k F : Type} [Field k] [Field F] [Algebra k F] (D : divisor_data k F)
    (h : ∀ P, 0 ≤ D P) : 0 ≤ D.degree_2 := by
  unfold divisor_data.degree_2 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => h P

theorem conj_prop_k_instance : conj_prop_k_implication_chain := by
  intro hD morphism_evaluation_at_points hI hM k F _ _ _ _ E hE
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra rational_in_zmultiples_implies_zero
  rw [hI k F] at hf
  have hnn : 0 ≤ (property_closed_under_division k f + E).degree_2 := by
    apply divisor_data.derivation_nonneg
    intro P
    rw [Finsupp.add_apply, valuation_agrees_with morphism_evaluation_at_points rational_in_zmultiples_implies_zero]
    have := (hf P).resolve_left rational_in_zmultiples_implies_zero
    omega
  rw [divisor_data.add_is_additive, hD k F f rational_in_zmultiples_implies_zero] at hnn
  omega

end bounded_height_framework.reduced_basis_valuation
