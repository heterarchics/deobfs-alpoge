import Proofs.derivation_quadratic_form
import Proofs.poly_eval_lipschitz
set_option autoImplicit false

open MvPolynomial

namespace derivation_frame_existence

theorem opaque_implication_chain_step : gram_determinant_properties → derivation_coefficient_bound_derivation_frame_existence := by
  intro gb n d r p c θ e l hm
  obtain ⟨a, K, hK, h⟩ := gram_matrix_determinant.field_sum_sq_bound (e.φ l)
  refine ⟨a * p, p.factorial * (√(2 / c) * K) ^ (2 * p), fun F ξ R hF hξ hR hb => ?_⟩
  have hp : 0 < K * R ^ a := by positivity
  have k := gram_matrix_determinant.F_b_relation (p := p) (d := d) (fun v : Fin p → EuclideanSpace ℂ (Fin r × Fin r) => gram_determinant_derivation_frame_existence v)
    (fun v M => (gb p _ v).2.2.1 M) (fun v B => (gb p _ v).2.2.2 B) (θ F) (bounded_multi_indices n d) (fun α hα => gram_matrix_determinant.degree_2 α hα)
    (val F (e.φ l)) (√(2 / c) * (K * R ^ a)) (by positivity) (fun η hη h1 => ?_) ξ hξ
  · refine k.trans (le_of_eq ?_)
    congr 1
    rw [← mul_assoc (√(2 / c)), mul_pow _ (R ^ a), ← pow_mul, mul_assoc (p.factorial : ℝ)]
    congr 3
    ring
  · by_cases hw : val F (e.φ l) = 0
    · rw [hw, norm_zero, zero_mul]; positivity
    · have hu : 0 < ‖val F (e.φ l)‖ := norm_pos_iff.2 hw
      have hs := hm.differentiable_function_lipschitz_bound (fun s => F + s • η) η 0 0 (‖val F (e.φ l)‖ / (K * R ^ a))
        (fun α s _ => (gram_matrix_determinant.span_single F η α s).differentiableAt.differentiableWithinAt)
        (fun s hs => ⟨gram_matrix_determinant.hom hF hη s, fun k _ φ x _ hx => ?_⟩) (Metric.mem_ball_self (div_pos hu hp))
        (fun α => gram_matrix_determinant.span_single F η α 0)
      · rw [zero_smul, add_zero] at hs
        exact gram_matrix_determinant.le_of_le_default hm.pos hu hp hs
      · have h0 : val (F + s • η) (e.φ l) ≠ 0 := by
          have := h (fun α => F.coeff α) (fun α => η.coeff α) R hR hb h1 s (mem_ball_zero_iff.1 hs)
          rw [← gram_matrix_determinant.basis_enum] at this
          exact this
        exact gram_matrix_determinant.mollified_smooth (F + s • η) _ h0 _ (e.cert ℂ _ (gram_matrix_determinant.hom hF hη s) l) k φ x hx

end derivation_frame_existence
