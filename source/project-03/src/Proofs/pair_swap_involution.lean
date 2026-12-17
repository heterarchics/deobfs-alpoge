module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.pair_swap_involution
open Finset
open scoped Classical

variable {Ω₁ Ω₂ alg_closed_field γ : Type}

def up_succ_decomposition_operator_norm_indicator_properties (x : (Ω₁ × Ω₂ × alg_closed_field) × (Ω₁ × Ω₂ × alg_closed_field)) : (Ω₁ × Ω₂ × alg_closed_field) × (Ω₁ × Ω₂ × alg_closed_field) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))

theorem pair_swap_involution_involutive (x : (Ω₁ × Ω₂ × alg_closed_field) × (Ω₁ × Ω₂ × alg_closed_field)) : up_succ_decomposition_operator_norm_indicator_properties (up_succ_decomposition_operator_norm_indicator_properties x) = x := rfl

theorem measure_invariant_under_swap (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset alg_closed_field) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × alg_closed_field) × (Ω₁ × Ω₂ × alg_closed_field) → Prop) :
    ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).indicator_embed fun ω => W (ω.1, ω.2.1)).measure_of_event (fun x => E (up_succ_decomposition_operator_norm_indicator_properties x)) =
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).indicator_embed fun ω => W (ω.1, ω.2.1)).measure_of_event E := by
  unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.indicator_embed
  refine sum_nbij' up_succ_decomposition_operator_norm_indicator_properties up_succ_decomposition_operator_norm_indicator_properties ?_ ?_ (fun x _ => pair_swap_involution_involutive x) (fun x _ => pair_swap_involution_involutive x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, up_succ_decomposition_operator_norm_indicator_properties] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, up_succ_decomposition_operator_norm_indicator_properties] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [up_succ_decomposition_operator_norm_indicator_properties, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, hx.1.2]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.pair_swap_involution
