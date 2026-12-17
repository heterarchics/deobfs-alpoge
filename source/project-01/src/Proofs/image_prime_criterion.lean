import Proofs.irreducibility_framework
import Proofs.poly_nonvanishing_transcendence

namespace ideal_saturation_main_theorems

theorem auxiliary_data_implies_image_prime : auxiliary_data_spectral_sl2_analytic → preconnected_nonvanishing_set := fun _ _ w r Δ => nonvanishing_polynomials_and_specialization.restrict_analytic_to_real_segment Metric.isOpen_ball (convex_ball w r) Δ

end ideal_saturation_main_theorems
