import Proofs.chart_compatibility_connection
import Proofs.compact_quadratic_smooth_lift

set_option autoImplicit false

noncomputable section

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem main_implication_spectral_sl2_analytic_8 : base_hypotheses_spectral_sl2_analytic_3 → g_property := by
  intro h n V _ _ _ G
  exact ⟨inverse_sq_list.bound G h.germ_at_zero h.G2 h.form_preservation_diophantine h.dvr_uniformizer_order, fun τ W w W' φ u y hτ hφ hu h0 =>
    inverse_sq_list.contdiff_smul_gamma_covariantDeriv_eq G h.e_two_arg_function h.field_torsion_bound h.weighted_finsupp_sum_def h.E2 hτ h.G2 hφ hu h0⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
