import Proofs.spectral_sl2_triple
import Proofs.holomorphic_differentiability
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem smooth_implies_analytic_alias : smooth_implies_analytic_spectral_sl2_analytic_3 := fun _ _ _ _ _ _ _ _ f _ o d => contDiffOn_infty.2 fun n => e_two_arg_function.analytic_on_nhd_of_slice_diff o n f d

end ideal_saturation_main_theorems.spectral_sl2_analytic
