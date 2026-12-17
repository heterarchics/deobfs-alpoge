import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

theorem opaque_implication_ultraproduct_valuation_hierarchy_3 (h : prop_level_11_valuation_approximation_hierarchy_2) : submodule_weight_bounds := by
  intro K L _ _ _ _ _ _ Φ Φ' d S S' hO U hU
  let W : ValuationSubring K := U.comap (algebraMap K L)
  have index_map_fin2_to_fin7 : weighted_homogeneous_support_condition W U := fun _ => Iff.rfl
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → is_fixed V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ ((index_map_fin2_to_fin7 _).1 (by rw [map_ratCast]; exact hU q))
  have hW : is_fixed W := fun q => (index_map_fin2_to_fin7 _).1 (by rw [map_ratCast]; exact hU q)
  obtain ⟨j, hj, η, γ, h_gamma_bound_4, eη, up⟩ := h.bounded_set_height_condition K L Φ d S W U hW index_map_fin2_to_fin7
  obtain ⟨s, γ', sU, ⟨x₀, m₀, d₀⟩, low⟩ := h.valuation_bound_8 K L Φ' d S' U hU
  have le : ∀ V a a', S.has_nat_size V a → S'.has_nat_size V a' → (S.Le S' V ↔ V.valuation a ≤ V.valuation a') :=
    fun V a a' p p' => (h.model_bounded_3 L V _ _ _ _ _ a Φ.pos S.nonzero_condition_2 p).2 _ _ _ _ _ a' Φ'.pos S'.nonzero_condition_2 p'
  have n' : γ' ≠ 0 := (low U hU sU).1.1
  have mem : ∀ V : ValuationSubring L, η / γ' ^ j ∈ V ↔ V.valuation η ≤ V.valuation γ' ^ j := fun V => by
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using n')) _)]
  rw [le U γ γ' h_gamma_bound_4 (low U hU sU).1, ← pow_le_pow_iff_left₀ zero_le zero_le hj.ne', ← eη, ← mem]
  refine h.valuation_membership_2 K L W hW U s _ index_map_fin2_to_fin7 sU ⟨x₀, m₀, fun a => d₀ ?_⟩ (fun O o uniformizer_valuation_ring_uniformizer => ?_) fun V sV x m mv => ?_
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x₀
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
    exact d.map_algebraMap c
  · obtain ⟨a, property_B_monotone_in_R, la⟩ := up O fun a _ => o a
    exact (mem O).2 (la.trans (pow_le_pow_left₀ zero_le
      ((le O a γ' property_B_monotone_in_R (low O (rat O fun a _ => o a) uniformizer_valuation_ring_uniformizer).1).1 (hO O o)) j))
  · have c : ∀ a ∈ W, algebraMap K L a ∈ V.V := fun a => (V.above a).2
    obtain ⟨a, property_B_monotone_in_R, la⟩ := up V.V c
    obtain ⟨b, v, eval_sum_poly, lb⟩ := h.integral_element_valuation_bound_valuation_bound_substitution K L Φ d S V.V (rat _ c)
    obtain ⟨formal_derivative_of_bivariate_poly, monomial_weight, -⟩ := h.derive K L W hW d (fun e => d₀ (by simp [e])) V x mv
    have := (V.V.valuation_le_one_iff _).2 (monomial_weight v)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using formal_derivative_of_bivariate_poly))] at this
    refine (mem _).2 (la.trans (pow_le_pow_left₀ zero_le ?_ j))
    exact ((h.model_bounded_3 L _ _ _ _ _ _ a Φ.pos S.nonzero_condition_2 property_B_monotone_in_R).1 b eval_sum_poly).trans_le
      (lb.trans (this.trans ((low _ (rat _ c) sV).2 x m)))

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
