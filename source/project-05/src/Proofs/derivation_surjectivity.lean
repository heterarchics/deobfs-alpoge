module
public import Proofs.finite_dim_subfield
public import Proofs.ideal_vanishing_reduction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

theorem derivation_surjectivity_implies_all_values_empty : derivation_to_final_implication := by
  intro hD h_cond_3
  refine main_namespace_theorem_derivation_height_main _ ?_ h_cond_3
  intro k _ _ r ι ρ hρ ω G hS h_span_ideal hΛ E K _ _ _ _ _ _ _ o ξ hIn hadj Γ hΓ h_second_component_13
  haveI : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  obtain ⟨F, hF, h_field_2⟩ := opaque_finite_dim_subfield_existence k r ι ρ hρ ω G E Γ hΓ
  refine hD k r ι ρ hρ ω G hS h_span_ideal hΛ E K o ξ hIn hadj F hF fun q hq => ?_
  obtain ⟨γ, hγ, x, hx, hxq, hx'⟩ := h_second_component_13 q hq
  have hxo : x o = 1 := by
    have := hx' (X o - 1) (by simp [hIn.2.1])
    simpa [sub_eq_zero] using this
  exact ⟨x, h_field_2 γ hγ x o hx hxo, hxq, hx'⟩

end valuation_height_bounds_4.derivation_height_main
