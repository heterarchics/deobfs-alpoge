import Proofs.shimura_variety_field_data

noncomputable section

namespace bounded_height_framework.definable_field_height_frame

open reduced_basis_valuation IntermediateField

def definable_intermediate_field (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] : IntermediateField k Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[k] Ω') (j j' : F →+* F'), compatible_field_extension i.toRingHom j → compatible_field_extension e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

def subst_degree_bounds : Prop :=
  (∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F], 2 ≤ genus_2 Ω F →
    (definable_intermediate_field k Ω F).FG ∧ Algebra.trdeg k (definable_intermediate_field k Ω F) ≤ (3 * genus_2 Ω F - 3 : ℕ)) ∧
  ∀ g ≥ 2, ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra k ℂ] [Algebra k Ω]
    [IsScalarTower k ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g → Algebra.trdeg k (definable_intermediate_field k Ω F) = (3 * g - 3 : ℕ) ∧
      (definable_intermediate_field k Ω F : Set Ω) ⊆ finite_set_of_pullbacks Ω F ∧ Algebra.IsAlgebraic (adjoin ℂ (definable_intermediate_field k Ω F : Set Ω)) Ω

end bounded_height_framework.definable_field_height_frame
