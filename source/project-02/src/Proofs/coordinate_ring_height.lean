import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem coordinate_ring_height_one_result : valuation_integrality_derivations := by
  intro eventually_near_zero_2 h_intro_var_2 gauss_valuation_on_polynomials L K _ _ _ _ X n b q w hn hX hw
  refine h_intro_var_2 L K n (X.local_deriv_bound b) (eventually_near_zero_2 L K X n hn hX b) q w fun p hpq hp => ?_
  obtain ⟨O, hO, h_open_bound⟩ := gauss_valuation_on_polynomials L K n (X.local_deriv_bound b) (eventually_near_zero_2 L K X n hn hX b) hn p hp
  have h : w ∈ O := hw O p hO.2.1 hpq h_open_bound
  rw [← h_open_bound]
  exact h

end bounded_height_framework.height_valuation_transfer
