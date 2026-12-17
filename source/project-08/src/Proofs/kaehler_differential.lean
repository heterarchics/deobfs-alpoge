module
public import Proofs.hensel_embedding_extension
public import Proofs.valuation_separable_extension

@[expose] public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open IntermediateField

theorem kaehler_differential_surjectivity_holds : kaehler_differential_surjectivity := by
  intro k K _ _ _ _ t ht _
  obtain ⟨δ, -, hD⟩ := valuation_height_bounds_4.heights_valuations_kahler.integral_closure_valuation_3.valuation_exp_bounds.exists_derivation_dual_to_kahler_generator k K t ht
  intro ω
  have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hle : Submodule.span K (Set.range (KaehlerDifferential.D k K)) ≤
      K ∙ KaehlerDifferential.D k K t := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hD u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.mp (hle hω)

end valuation_height_bounds_4.quadratic_field_height_bounds
