import Proofs.k_data_frame_bundle
import Proofs.valuation_transfer_poly

namespace ideal_saturation_main_theorems.K

theorem stalk_function_field_integral_scheme : k_data_bundle_structure → iterative_approximation_estimates := by
  intro o k Ω E _ _ _ _ _ _ _ _ n r m z D y D' μ w π hz hy pi_ne_zero_3 h
  obtain ⟨m', π', p, q⟩ := valuation_transfer_polynomials.from_avg o.main_result_6_2 hz hy.tb pi_ne_zero_3
  refine ⟨m', π', p, fun O u i D₁ d un f I => ?_⟩
  obtain ⟨u', i', D₂, d', e, f', a⟩ := q O u i D₁ d f
  obtain ⟨J, b, c⟩ := a I
  have := h O u' i' D₂ d' (e ▸ un) f' J
  rw [e, show wt J i' = wt I i from b] at this
  exact (congrArg (fun x => O.valuation (x * _)) c).trans_le this

end ideal_saturation_main_theorems.K
