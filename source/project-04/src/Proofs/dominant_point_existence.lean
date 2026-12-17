import Proofs.valuation_transcendence_2
import Proofs.valuation_approximation_transfer
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_approximation_dominant_point
theorem distance_inequality_on_interval : transcendence_main_conjectures.dominant_point_existence := by
  intro k _ _ _ K ι ν _ _ _ _ ξ a y X hy hi x hx
  by_cases h : ∀ i, ∑ j, a i j * x j = 0
  · exact ⟨x, hx, h, .inl rfl⟩
  obtain ⟨i, p0⟩ := not_forall.1 h
  obtain ⟨E, _, _, curry_pair, α, v, w, s, q, fatou_component, hw, hs⟩ := to_multilinear_map hy hi (fun P z => hx z) p0
  exact ⟨s, fun P z => val hw P (q P z), hs, .inr ⟨E, _, _, curry_pair, α, v, w, fatou_component, hw, fun _ _ u P z => val u P (q P z)⟩⟩
end transcendence_main_conjectures.valuation_approximation_dominant_point
