import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem dual_eq (J : FractionalIdeal (𝓞 K)⁰ K) (left_kernel_of_one_minus_eps : J ≠ 0) :
    dual_set_trace_integer (J : Set K) = (FractionalIdeal.dual ℤ ℚ J : Set K) := by
  ext x
  rw [SetLike.mem_coe, FractionalIdeal.mem_dual left_kernel_of_one_minus_eps]
  change (∀ a ∈ (J : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * x) = z) ↔ _
  simp only [SetLike.mem_coe, Algebra.traceForm_apply, RingHom.mem_range,
    eq_intCast, mul_comm x]
  exact forall₂_congr fun _ _ => exists_congr fun _ => eq_comm

theorem abs_norm_dual (J : FractionalIdeal (𝓞 K)⁰ K) (left_kernel_of_one_minus_eps : J ≠ 0) :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ J) =
      (FractionalIdeal.absNorm J * |(discr K : ℚ)|)⁻¹ := by
  rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ, map_mul, map_inv₀,
    ← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
    ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K, Nat.cast_natAbs, Int.cast_abs, mul_inv, mul_comm]

end mellin_transform_zeta

end invariant_function_structure
