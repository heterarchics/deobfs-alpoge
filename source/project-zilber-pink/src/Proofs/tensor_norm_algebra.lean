import Mathlib
import Proofs.tensor_product_norm_map
import Proofs.galois_tensor_action

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem tensor_norm_algebra_map [FiniteDimensional K M] [IsGalois K M] (y : M) :
    p_adic_norm_formula K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, multiplicative_action_instance K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [multiplicative_action_instance, Algebra.TensorProduct.includeRight_apply]
  unfold p_adic_norm_formula
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
