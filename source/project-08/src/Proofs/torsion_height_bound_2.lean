module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

theorem galois_stable_torsion_height_bound (hr : canonical_subgroup_is_algebraic) (ho : weierstrass_abc_bound) (he : canonical_subgroup_height_bound)
    (hc : j_invariant_height_inequality) : height_bound_galois_stable_torsion := by
  obtain ⟨B, hB⟩ := he
  obtain ⟨C, hC⟩ := hc B
  refine ⟨C, fun F _ _ W p T hΔ hp h3 hT hst => ?_⟩
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hC F p _ ρ hp h3 h0 hw (hB F W p T ρ hΔ hp h3 hT hρ)

theorem intermediate_field_torsion_height_bound (ho : valuation_divisibility_bound_for_torsion) (hc : height_bound_under_valuation_condition) : height_bound_intermediate_field_valuation_height_bounds_5 := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
    hC F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)⟩

end valuation_height_bounds_4
