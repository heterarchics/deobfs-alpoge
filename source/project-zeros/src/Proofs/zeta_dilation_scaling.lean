import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem zeta_scaling_dilation (S : Set K) (W : K → ℂ) {d : ℕ} (hd : d ≠ 0) (s : ℂ) :
    zeta_integral_sum ((fun x ↦ (d : K) * x) '' S) W s =
      ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) * zeta_integral_sum S (fun x ↦ W ((d : K) * x)) s := by
  classical
  have h_log_le_linear : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h_next_component : ∀ x : K, mixedEmbedding K ((d : K) * x) = (d : ℝ) • mixedEmbedding K x := by
    intro x
    rw [map_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hcone : ∀ x : K, mixedEmbedding K ((d : K) * x) ∈ mixedEmbedding.fundamentalCone K ↔
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K := by
    intro x
    rw [h_next_component]
    exact mixedEmbedding.fundamentalCone.smul_mem_iff_mem (by exact_mod_cast hd)
  let e : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ≃
      {x : K // x ∈ (fun x ↦ (d : K) * x) '' S ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} :=
    { toFun := fun x ↦ ⟨(d : K) * x, ⟨x, x.2.1, rfl⟩, (hcone x).2 x.2.2⟩
      invFun := fun y ↦ ⟨(d : K)⁻¹ * y, by
        obtain ⟨⟨x, hx, hxy⟩, hy⟩ := y.2
        simp only at hxy
        have hx' : (d : K)⁻¹ * y = x := by rw [← hxy, inv_mul_cancel_left₀ h_log_le_linear]
        rw [hx']
        refine ⟨hx, (hcone x).1 ?_⟩
        rw [hxy]
        exact hy⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ h_log_le_linear _)
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left₀ h_log_le_linear _) }
  have hN : Algebra.norm ℚ (d : K) = (d : ℚ) ^ Module.finrank ℚ K := by
    rw [← map_natCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  unfold zeta_integral_sum
  rw [← e.tsum_eq, ← tsum_mul_left]
  congr 1
  funext x
  have habs : ((|Algebra.norm ℚ ((d : K) * (x : K))| : ℝ) : ℂ) =
      (((d : ℝ) ^ Module.finrank ℚ K : ℝ) : ℂ) * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) := by
    rw [map_mul, hN]
    push_cast [abs_mul, abs_pow]
    simp
  change W ((d : K) * (x : K)) * ((|Algebra.norm ℚ ((d : K) * (x : K))| : ℝ) : ℂ) ^ (-s) = _
  rw [habs, mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast
  ring

end mellin_transform_zeta

end invariant_function_structure
