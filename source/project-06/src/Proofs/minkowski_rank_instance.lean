import Proofs.root_height_descent
import Proofs.matrix_determinant_bound_2

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

theorem instance_algebraic_number_theory_minkowski_2 : matrix_rank_preservation_algebraic_number_theory_minkowski := by
  intro F _ _ m n A l hl hA
  classical
  set B := A.map (algebraMap (𝓞 F) F) with hB
  obtain ⟨a, c, ha, det_bound_divisibility⟩ := bounded_height_framework.D.matrix_full_rank_submatrix_det.matrix_full_rank_submatrix_det_nonzero B
  set δ : 𝓞 F := (A.submatrix a c).det with hδ
  have h_det_eq_7 : ((δ : 𝓞 F) : F) = (B.submatrix a c).det := RingHom.map_det _ _
  have h_delta_nonneg : δ ≠ 0 := by
    intro h0
    apply det_bound_divisibility
    rw [← h_det_eq_7, h0]
    rfl
  refine ⟨δ, h_delta_nonneg, ?_, ?_⟩
  ·
    have hk : B.rank ≤ m := by
      simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := ((m + n + 1 : ℕ) : ℝ) * Real.exp l with hY
    have h_r_bound_le_qy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
      (Real.one_le_exp hl)
    have h_p_divides : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l := by
      intro i j
      have h1 := Real.exp_le_exp.2 (hA (a i) (c j))
      rw [log_house, Real.exp_log (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    have hfac : ((B.rank.factorial : ℕ) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank := by
      exact_mod_cast (Nat.factorial_le_pow B.rank).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house ((δ : 𝓞 F) : F) ≤ Y ^ (m + n) := by
      calc house ((δ : 𝓞 F) : F)
            ≤ (Fintype.card (Fin B.rank)).factorial * Real.exp l ^ Fintype.card (Fin B.rank) :=
            house_determinant_bound_root_height_bounds_3 _ _ (Real.exp_pos l).le h_p_divides
        _ = (B.rank.factorial : ℝ) * Real.exp l ^ B.rank := by rw [Fintype.card_fin]
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank * Real.exp l ^ B.rank :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = Y ^ B.rank := by rw [hY, mul_pow]
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ h_r_bound_le_qy (by omega)
    calc log_house δ ≤ Real.log (Y ^ (m + n)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_r_bound_le_qy) hh)
      _ = (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, hY, Real.log_mul (by positivity) (Real.exp_pos l).ne', Real.log_exp]
          push_cast
          ring
  ·
    intro K _ φ h_phi_ne_zero_2
    have det_ne_zero_3 : ((A.map φ).submatrix a c).det ≠ 0 := by
      have : (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) := rfl
      rw [this, ← RingHom.map_det]
      exact h_phi_ne_zero_2
    calc B.rank = Fintype.card (Fin B.rank) := (Fintype.card_fin _).symm
      _ ≤ (A.map φ).rank := bounded_height_framework.D.matrix_full_rank_submatrix_det.cardinality_bound_from_nonsingular_submatrix _ a c det_ne_zero_3

end bounded_height_framework.algebraic_number_theory_minkowski
