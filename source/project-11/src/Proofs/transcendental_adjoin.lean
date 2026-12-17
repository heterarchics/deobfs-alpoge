import Proofs.valuation_residue_zero
import Proofs.valuation_norm_multiplicative
import Proofs.valuation_extension_maps

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
def adjoin_simple_to_algebraic_closure (x : F) : field_extension_with_base_equiv k k⟮x⟯ k F := field_extension_with_base_equiv.linear_2 (IntermediateField.val k⟮x⟯)

variable {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x)
include hx

theorem transcendental_restrict_scalars_finite_dim_applied : transcendental_extension_class_valuation_derivation_degree k k⟮x⟯ := by
  refine transcendental_extension_class_valuation_derivation_degree.sub_2 _ fun e => hx.1 ?_
  have hmem : x ∈ (⊥ : IntermediateField k F) := e ▸ IntermediateField.mem_adjoin_simple_self k x
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem adjoin_simple_gen_transcendental_separable : transcendental_separable_char_p_frobenius_coefficients k (IntermediateField.AdjoinSimple.gen k x) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).1 ?_, ⟨fun y => ?_⟩⟩
  · rw [AdjoinSimple.algebraMap_gen]
    exact hx.1
  · have hy : y ∈ k⟮AdjoinSimple.gen k x⟯ := by
      have is_unit_preserved_under_ring_map : ((k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯)) = k⟮x⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val,
          AdjoinSimple.coe_gen]
      have : (y : F) ∈ (k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯) := by
        rw [is_unit_preserved_under_ring_map]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 this
      exact (Subtype.ext hzy : z = y) ▸ hz
    exact isSeparable_algebraMap (F := k⟮AdjoinSimple.gen k x⟯) ⟨y, hy⟩

end multivariate_polynomial_homogeneous.valuation_trace_derivations
