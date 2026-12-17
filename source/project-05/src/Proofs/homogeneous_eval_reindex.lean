module
public import Proofs.gluing_data_height_bound
import Proofs.homogeneous_aeval_scaling_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open MvPolynomial

theorem differential_operator_identity {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {deg : w_type → ℕ}
    (h_main_hyp : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : gluing_data ρ) (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (h_cross_block : z o = 1) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) := by
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have z_decomposition : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ z z := by
    refine ⟨hy.1, fun i => ⟨(hy.2 i).1, ?_⟩⟩
    have h := congrArg (aeval z) (h_main_hyp i).sum_X_mul_pderiv
    simpa [map_sum, (hy.2 i).1] using h
  have hsep : ∑ l, aeval z (ω.c a b l) * z l = 0 :=
    (ω.separation_valuation_existence F z z z_decomposition).2 ⟨1, by simp⟩ a b
  have h_triangle_ineq := ω.glue F z y hy a b o
  rw [h_cross_block, one_pow, one_mul] at h_triangle_ineq
  have hL : ∑ l, aeval z (ω.c a o l) * y l =
      (∑ l, aeval z (ω.c a b l) * y l) / z b ^ (ω.M + 1) := by
    rw [h_triangle_ineq, mul_div_cancel_left₀ _ (pow_ne_zero _ hzb)]
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) * ∑ l, aeval z (ω.c a b l) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).aeval_homogeneous_scaling_aeval_scaling]
    ring
  rw [hL, hR, hsep, mul_zero, sub_zero]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
