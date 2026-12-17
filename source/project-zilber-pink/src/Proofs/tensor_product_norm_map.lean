import Mathlib

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

noncomputable def multiplicative_action_instance (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom

noncomputable def units_map_tensor_equiv (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (multiplicative_action_instance K M F τ).toMonoidHom

noncomputable def p_adic_norm_formula [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, multiplicative_action_instance K M F τ x

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
