import Proofs.product_manifold_charts
import Proofs.chart_integral_bound
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem opaque_type_implication : extended_hypotheses_spectral_sl2_analytic_3 → measurable_partition_bound_spectral_sl2_analytic := fun C _ _ _ _ _ _ _ K _ h => ⟨chart_integral_determinant_bounds.matrix_content C h, chart_integral_determinant_bounds.all C K.atom_2 h⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
