import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField

theorem main_result_192 : alias_of_prop_d := by
  intro hc hL hR _ _ hS L Ω _ _ _ t hb a ha
  obtain ⟨N, -, haN, -⟩ := hL L Ω t hb finite_intermediate_fields.app_bot {a}
  obtain ⟨h_hom_bound, π, hπ⟩ := hR L Ω t hb N
  have := h_hom_bound
  have add_order_eq_n := hπ.2.2
  set a' : N.1 := ⟨a, haN a (Finset.mem_singleton_self a)⟩
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  set ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ := (property_closed_under_division L a').mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero with hψ
  have h_sum_elim_eq_2 : (fun b : ring_hom_data L t => neg_log (b.1 a)) = fun b => ψ (π b) * b.stdBasis_x N := by
    funext b
    rw [hψ, Finsupp.mapRange_apply, valuation_agrees_with hc.valuation_finite_support_3 ha', ← add_order_eq_n b a']
  obtain ⟨h_contour_integral_eq, h_sieve_weight⟩ := hS L Ω t hb N π hπ ψ
  rw [h_sum_elim_eq_2]
  refine ⟨h_contour_integral_eq, ?_⟩
  rw [h_sieve_weight]
  have hsum : ψ.sum (fun _ x => x) = ((property_closed_under_division L a').degree_2 : ℝ) := by
    rw [hψ, Finsupp.sum_mapRange_index (fun _ => rfl), divisor_data.degree_2, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
  rw [hsum, hc.valuation_sep L N.1 a' ha']
  simp

end bounded_height_framework.reduced_basis_valuation
