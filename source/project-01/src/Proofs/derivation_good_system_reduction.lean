import Proofs.jacobian_valuation_model
import Proofs.valuation_subring_dual_basis

set_option autoImplicit false
namespace derivation_frame_existence
open polynomial_structure_invariance
theorem derivation_axioms_to_good_system_reduction : derivation_axioms → reducible_to_good_system := by
  intro shift_deriv k K L J _ _ _ _ _ _ _ _ _ _ p m O Z τ O' s m0 h
  choose q z c M hz hc hD hs using fun j => (h j).2.2
  obtain ⟨ρ, r, e, t, h1, h2, h3⟩ := extend_derivations_to_adjoin m0 O O' s q (fun i => ev k (z i.1 i.2) (z i.1 i.2)) (fun a => ev k (τ a) 1) c M
    (fun j x hx => ValuationSubring.mem_comap.1 ((h j).1.ge hx)) (fun j => (h j).2.1) hc (fun D j b => by
      obtain ⟨D', e⟩ := ((shift_deriv k L).2.2 K).1 D
      simpa only [ev_eq_z, e, div_one, map_div₀] using hD j D' b) hs
  exact ⟨ρ, ⟨r, fun l => z (e l).1 (e l).2, t, fun l => hz _ _, fun D a => (div_one _).symm.trans (h1 D a), h2⟩, h3⟩
end derivation_frame_existence
