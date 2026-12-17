import Proofs.bounded_height_extension_2

namespace abelian_variety_computability.primitive_element_and_adjoin_construction
open NumberField Module Height

theorem extend_field_preserve_log_height {F : setup_hypotheses_bundle} [NumberField F] (F' : IntermediateField F hypothesis_bundle_discriminant_height_main) [NumberField F']
    {ι : Type} (y : ι → F') :
    ∃ (F'' : setup_hypotheses_bundle) (_ : NumberField F'') (y'' : ι → F''), F ≤ F'' ∧ (∀ l, (y'' l : hypothesis_bundle_discriminant_height_main) = y l) ∧
      finrank ℚ F'' = finrank ℚ F * finrank F F' ∧ logHeight y'' = logHeight y := by
  have : NumberField (F'.restrictScalars ℚ) := ‹NumberField F'›
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  refine ⟨F'.restrictScalars ℚ, inferInstance, fun l => ⟨y l, (y l).2⟩, fun x hx => ?_, fun _ => rfl,
    (Module.finrank_mul_finrank ℚ F F').symm, rfl⟩
  exact (IntermediateField.mem_restrictScalars ℚ).2 (F'.algebraMap_mem ⟨x, hx⟩)

end abelian_variety_computability.primitive_element_and_adjoin_construction
