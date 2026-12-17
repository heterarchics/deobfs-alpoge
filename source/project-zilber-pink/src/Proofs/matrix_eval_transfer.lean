import Proofs.field_jacobian_criterion_3

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.One

namespace subchain_four_dependencies

variable {k : Type} [Field k] {d s : ℕ}


theorem scalar_mul_matrix_col_expand (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem matrix_product_div_distribute {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem mv_poly_eval_matrix_product (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    partial_derivative_log_ratio t ((C * v) b) f = ∑ b', C b b' * partial_derivative_log_ratio t (v b') f := by
  simp only [partial_derivative_log_ratio, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem ramification_index_transfer {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : place_extension_ramification) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : is_upper_bound_valuation (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : place_compatibility P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : is_upper_bound_valuation (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end subchain_four_dependencies

open subchain_four_dependencies in
theorem subchain_four_dependencies_implies_main_result : subchain_four_dependencies := by
  intro h_intro_58 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ lift_scale_factor W w P m C hG valuation_shift hW hψ h_intro_var_31
  obtain ⟨-, -, -, -, h_min_bound_2, h_intro_var_17⟩ := hG
  have hentry : ∀ b a, P a (sc_bound_coefficient x₀ ((C * v) b)) ≤ Real.exp (lift_scale_factor (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := h_intro_var_31 b
    refine valuation_shift (P a) w ((C * v) b) c e (ramification_index_transfer hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := h_min_bound_2 fun b' => t * C b b'
      exact ⟨γ, by rwa [scalar_mul_matrix_col_expand]⟩
    · intro f hf rational_in_zmultiples_implies_zero
      obtain ⟨l, hxl, hVl⟩ := h_intro_var_17 f hf rational_in_zmultiples_implies_zero
      have h1 : (C * V) b l / x l = partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) ((C * v) b) f := by
        rw [matrix_product_div_distribute, mv_poly_eval_matrix_product]
        simp only [hVl]
      have h2 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine h_intro_58 L W.val s (Matrix.of fun b a => ψ a (sc_bound_coefficient x₀ ((C * v) b)))
    (fun a => (Real.exp (lift_scale_factor (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (sc_bound_coefficient x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end bounded_height_framework.field_jacobian_criterion_main
