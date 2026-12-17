import Mathlib
import Proofs.galois_tensor_action

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem invariant_product_over_zpowers [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    p_adic_norm_formula K M F x = ∏ i ∈ Finset.range (orderOf σ), multiplicative_action_instance K M F (σ ^ i) x := by
  unfold p_adic_norm_formula
  symm
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' : a < orderOf σ := Finset.mem_range.mp ha
    have hb' : b < orderOf σ := Finset.mem_range.mp hb
    exact pow_injOn_Iio_orderOf ha' hb' hab
  · intro τ _
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr (hσ τ)
    refine ⟨k % orderOf σ, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos σ)))
    · simp only
      rw [pow_mod_orderOf]
      exact hk
  · intro _ _
    rfl

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
