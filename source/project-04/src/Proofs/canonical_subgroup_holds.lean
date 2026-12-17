module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

theorem algebraic_canonical_subgroup_holds : algebraic_canonical_subgroup_prop := by
  classical
  intro height_invariance_under_field_embedding h_nonzero_conductor F _ _ W p T hp hT hstab
  have : IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F (AlgebraicClosure F)
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T) =
        division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T := by
    intro σ
    have add_order_eq_n : addOrderOf (galois_action_morphism_group W σ T) = p := by
      rw [addOrderOf_injective _ (Affine.Point.map_injective _) T, hT]
    exact (height_invariance_under_field_embedding F _ _ W σ.toAlgHom p T).symm.trans (h_nonzero_conductor _ _ p _ _ hp hT add_order_eq_n (hstab σ))
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)

end valuation_height_bounds_4
