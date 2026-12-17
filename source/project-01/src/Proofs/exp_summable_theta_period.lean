import Proofs.empty_module_20

namespace bounded_height_framework_2.gaussian_theta_transformations

open Complex Matrix

theorem summable_exponential_on_upper_half_plane {t : ℂ} (ht : 0 < t.im) (a b : ℂ) : Summable fun n : ℤ =>
    ‖exp (Real.pi * I * ((n + a) * (t * (n + a))) + 2 * Real.pi * I * ((n + a) * b))‖ := by
  refine (((summable_jacobiTheta₂_term_iff (a * t + b) t).2 ht).mul_left
    (exp (Real.pi * I * (a * t * a + 2 * a * b)))).norm.congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]
  congr 2
  ring

theorem genus2_frame_multiplicativity_gaussian_theta_transformations_2 : genus2_frame_multiplicativity_gaussian_theta_transformations_3 := fun M τ _ hτ => by
  have ht : 0 < (τ 0 0).im := hτ.2.diag_pos (i := 0)
  refine ⟨⟨isSymm_diagonal _, ?_⟩, fun c => ?_⟩
  · rw [embed_1x1_to_2x2, diagonal_map rfl]
    exact PosDef.diagonal fun _ => ht
  simp only [theta_series_zero_linear_term, theta_series_with_shift_gaussian_theta_transformations_3, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq,
    ← (piFinTwoEquiv fun _ => ℤ).symm.tsum_eq, dotProduct, mulVec, Fin.sum_univ_one]
  refine Eq.trans (tsum_congr fun n => ?_)
    (tsum_mul_tsum_of_summable_norm (summable_exponential_on_upper_half_plane ht _ _) (summable_exponential_on_upper_half_plane ht _ _)).symm
  rw [← exp_add]
  simp [embed_1x1_to_2x2, frame_split_equiv]
  ring_nf

end bounded_height_framework_2.gaussian_theta_transformations
