import Proofs.product_manifold_charts
import Proofs.schur_complement_determinant

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open derivation_frame_existence.spectral_sl2_analytic

theorem gramian_properties_imply_determinant_bound : gramian_properties → determinant_bound_inequality := fun gp N n r x T A l S u s hT hs => by
  obtain ⟨w, μ, a, b, κ, c, d⟩ := schur_complement_determinant_factorization.from_avg gp finProdFinEquiv x T A l S hT
  have e := pow_le_pow_left₀ (norm_nonneg _) (hs w a) 2
  rw [norm_mul] at e
  rw [norm_mul, b, d]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul c e (sq_nonneg _) (by positivity)) (sq_nonneg μ))

end ideal_saturation_main_theorems.spectral_sl2_analytic
