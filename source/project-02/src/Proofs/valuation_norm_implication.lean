import Proofs.order_vanishing_coefficients
import Proofs.quotient_eval_norm_bounds
import Proofs.rational_function_pole_bound
import Proofs.tendsto_near_pole

open Set Filter Bornology

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open discriminant_fiber_algebra

theorem valuation_norm_equivalence_chain_holds : prop_implication_chain_a_hahn_series_approximation := by
  intro _ e h_matrix_identity_2 hgr A γ k φ f a D ω hA hk hφ hf hn hr
  obtain ⟨b, hb⟩ := (e.disc_and_sep A γ k φ f hA hk hφ hf).1
  have homogeneous_form_eval_diophantine_approximation_main_2 := eventually_fiber_cardinality_eq_k e.disc_and_sep hA hk hφ hf
  obtain ⟨hd, hd'⟩ := h_matrix_identity_2 A γ k φ f ω hA hk hφ hf
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := hr.maps_to_zero hk hφ
    simp [winding_number_integral, triple_from_pair]
  obtain ⟨n, ho⟩ : ∃ n : ℕ, a.1.order = -n := ⟨(-a.1.order).toNat, by have := hA.1 a a.2; omega⟩
  obtain ⟨c, hc, R, hR⟩ := hgr A γ k n φ a hA hk hφ ha ho
  have h_det_norm_lower_bound : ∀ᶠ T : ℂ in cobounded ℂ, R < ‖T‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  refine ⟨fun h => ⟨(hr.nondegeneracy_iff hk hφ ha ho).2 (lt_of_not_ge fun hle => h.ne ?_),
    hd' a D hr (cofinite_sum_representable_as_polynomial_product hb hk homogeneous_form_eval_diophantine_approximation_main_2 hr.1 h)⟩, fun h => order_finite_under_growth_conditions hb
      (bounded_ratio_near_pole hb hk homogeneous_form_eval_diophantine_approximation_main_2 hn hr.1 fun y => ((hd h.2).2 a D y hr).imp fun _ hQ => hQ.2) ?_⟩
  · obtain ⟨c', hc', hl⟩ := quotient_eval_norm_lower_bound hc hr.1 hk hle
    refine order_infinite_at_infinity hc' ?_
    filter_upwards [hl, h_det_norm_lower_bound, homogeneous_form_eval_diophantine_approximation_main_2.filter_mono (le_cofinite ℂ)] with T hl hT hcard
    obtain ⟨x, rfl⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hk.ne')
    exact ⟨x, rfl, hl _ (hR x hT).1⟩
  · obtain ⟨C, hu⟩ := quotient_eval_norm_upper_bound hc ((hr.nondegeneracy_iff hk hφ ha ho).1 h.1)
    refine ⟨k, C, hk, ?_⟩
    filter_upwards [hu, h_det_norm_lower_bound] with T hu hT
    rintro x rfl
    exact hu _ (hR x hT).2

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
