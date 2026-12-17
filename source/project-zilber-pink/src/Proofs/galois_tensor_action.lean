import Mathlib
import Proofs.tensor_product_norm_map

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem tensor_action_on_pure_tensor (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    multiplicative_action_instance K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [multiplicative_action_instance, Algebra.TensorProduct.map_tmul]

theorem gl_rep_one (x : F ⊗[K] M) : multiplicative_action_instance K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [tensor_action_on_pure_tensor]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem action_composition_group_action_height_bounds_2 (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    multiplicative_action_instance K M F (τ * τ') x = multiplicative_action_instance K M F τ (multiplicative_action_instance K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [tensor_action_on_pure_tensor, tensor_action_on_pure_tensor, tensor_action_on_pure_tensor, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem tensor_action_fixes_algebra_map (τ : M ≃ₐ[K] M) (c : F) :
    multiplicative_action_instance K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (multiplicative_action_instance K M F τ).commutes c

theorem unit_tensor_action_mul (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    units_map_tensor_equiv K M F (τ * τ') x = units_map_tensor_equiv K M F τ (units_map_tensor_equiv K M F τ' x) := by
  exact Units.ext (action_composition_group_action_height_bounds_2 τ τ' (x : F ⊗[K] M))

theorem tensor_action_pow (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    multiplicative_action_instance K M F (τ ^ i) x = (multiplicative_action_instance K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, gl_rep_one, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, action_composition_group_action_height_bounds_2, ih, Function.iterate_succ_apply]

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
