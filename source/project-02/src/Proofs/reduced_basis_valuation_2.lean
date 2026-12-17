import Proofs.reduced_basis_valuation

namespace bounded_height_framework.reduced_basis_valuation

theorem theorem_reduced_basis_valuation : prop_j_l_m_r := by
  intro _ _ hU L Ω _ _ _ t hb N b
  obtain ⟨hpos, ⟨w, h_eval_eq_one, hw⟩, -⟩ := hU L Ω t hb N b
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hw
    simp [neg_log] at hw
    linarith
  refine ⟨w, hw0, fun b' hb' hs => ?_⟩
  rw [hs w h_eval_eq_one, hb'] at hw
  simp [neg_log] at hw
  linarith

end bounded_height_framework.reduced_basis_valuation
