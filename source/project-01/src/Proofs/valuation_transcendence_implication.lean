import Proofs.valuation_transcendence
import Proofs.valuation_algebraic_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_polynomial_degree_bounds
open MvPolynomial

theorem implication (adjugate_times_eval : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.transcendence_basis_height_transfer := by
  intro k K _ _ _ _ fg σ _ _ ι κ _ _ x y x1 tb e O b ⟨index_three, mem_valuation_subring, u, i, d, hu⟩
  have o := (adjugate_times_eval k K fg σ O u i d).1.2
  refine ⟨o, fun τ δ P ⟨p1, p2⟩ => le_antisymm (Finset.sup_le fun α m => ?_) ?_⟩
  · rw [eval_mv_poly_map, coeff_map]
    exact mollified_bound o ((Finset.le_sup (f := fun α => (P.coeff α).totalDegree) (support_map_subset _ _ m)).trans p2.le)
  · obtain ⟨α, m, s⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 fun z : P = 0 =>
      not_isUnit_zero (p1 0 fun α => by simp [z])) fun α => (P.coeff α).totalDegree
    obtain ⟨β, l⟩ := top adjugate_times_eval fg x1 tb e index_three mem_valuation_subring d hu (p := fun α => P.coeff α) p1 (mem_support_iff.1 m)
    have c : (eval_mv_poly_map y P).coeff β = aeval y (P.coeff β) := coeff_map _ _ _
    rw [← s, p2, ← c] at l
    refine l.trans (Finset.le_sup (f := fun α => O.valuation ((eval_mv_poly_map y P).coeff α)) (mem_support_iff.2 fun z => ?_))
    rw [z, map_zero] at l
    exact (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) δ).not_ge l

end transcendence_main_conjectures.valuation_polynomial_degree_bounds
