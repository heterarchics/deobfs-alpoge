import Proofs.chart_compatibility_connection
import Proofs.quadratic_isometry_invariant
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem implies_target_from_source : full_hypotheses → measure_normalization := fun H _ _ _ _ _ _ _ K _ K₀ Φ => gram_matrix_determinant.from_avg H K₀ K Φ
end ideal_saturation_main_theorems.spectral_sl2_analytic
