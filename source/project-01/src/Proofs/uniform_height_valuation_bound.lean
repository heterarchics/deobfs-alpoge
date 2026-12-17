import Proofs.span_submodule_heights
import Proofs.matrix_log_norm_bound
import Proofs.common_denominator_bound
import Proofs.finite_place_conductor
set_option autoImplicit false

open Module
theorem theta_abelian_variety_heights.P.uniform_height_bound_over_valuations (he : theta_abelian_variety_heights.height_logheight_formula) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) : theta_abelian_variety_heights.uniform_height_bound_over_valuations_theta_abelian_variety_heights := by
  intro F r D A fd hD h0 hA
  have : NumberField F := ⟨⟩
  choose y hy c c0 hc using hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) F, ∀ i, y i = algebraMap F theta_abelian_variety_heights.Q ∘ B i := ⟨fun i j => ⟨y i j, hy i j⟩, fun _ => rfl⟩
  have e : A = Matrix.diagonal c * B.map (algebraMap F theta_abelian_variety_heights.Q) := by
    ext i j
    rw [Matrix.diagonal_mul, hc i, hB i]
    rfl
  have index_three : B.det ≠ 0 := fun z => h0 (by
    rw [e, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero])
  have d : ∀ v, theta_abelian_variety_heights.is_eigenform_under_fixing_subgroup v A = theta_abelian_variety_heights.P.matrix_log_norm_product_formula.rel_iff_char_equiv v (B.map (algebraMap F theta_abelian_variety_heights.Q)) := fun v => by
    rw [← theta_abelian_variety_heights.P.matrix_log_norm_product_formula.matrix_log_norm_diag_invariant v (e ▸ h0), ← e]
    rfl
  have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have l : ∑ i, Height.logHeight (B i) + finrank ℚ F * (r * Real.log r) ≤ D * (∑ i, theta_abelian_variety_heights.ht (A i) + r * Real.log r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (add_nonneg
      (Finset.sum_nonneg fun i _ => (hk _ _ (A i) (A i)).1) (mul_nonneg r.cast_nonneg (Real.log_natCast_nonneg r))))
    rw [mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hk _ _ (A i) (A i)).2.1 (y i) ⟨c i, c0 i, hc i⟩, hB i, he (Fin r) F _ (B i), mul_div_cancel₀ _ n0.ne']
  have k := theta_abelian_variety_heights.P.matrix_log_norm_product_formula.uniform_height_bound_over_valuations (algebraMap F theta_abelian_variety_heights.Q) (fun _ n _ h => theta_abelian_variety_heights.P.rule_entry.norm_embedding_le_one n h) (fun _ _ h => reduction_valuation_roth.log_height_decomposition_reduction_valuation_roth h) index_three
  simp only [d]
  exact ⟨fun P v ratio_le_sum_cross => (k.1 P v ratio_le_sum_cross).trans l, fun φ v ratio_le_sum_cross => (k.2 φ v ratio_le_sum_cross).trans l⟩
