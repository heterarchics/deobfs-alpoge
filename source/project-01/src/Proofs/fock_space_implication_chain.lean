import Proofs.nondegenerate_polynomial
import Proofs.density_norm_bound
set_option autoImplicit false

namespace derivation_frame_existence.spectral_sl2_analytic
open Filter
theorem mollification_axioms_hold : entropy_admissibility → height_bound_system → monomial_inner_product_formula → height_bound_tower_estimates → polynomial_norm_transfer_inequality := by
  intro f_is_additive reduction_map_adjoin_preserved quadratic_form_gamma_determinant cyc n S _ _ M g h a b le u
  obtain ⟨μ, hμ⟩ := reduction_map_adjoin_preserved n
  obtain ⟨fin, lim⟩ := cyc n S M
  have t := fun P => (lim P u).norm.pow 2
  have := le_of_tendsto_of_tendsto' (t g) (((tendsto_finsetSum Finset.univ fun i _ => t (h i)).const_mul a).add ((t 1).const_mul b)) fun k => by
    obtain ⟨s, p, q, v, ratio_le_sum_cross, e⟩ := fin k u
    obtain ⟨f, pair_zero_eq_eq, hf⟩ := moment_density_extension.hermitian_norm (μ := μ) (m := M.m) (m' := M.m') M.ring_hom_preserves_adjoin_membership (fun g h => ((f_is_additive n S M).mm g h).2.1) p q v fun i j => moment_density_extension.computable_pair_computable_function_closure_5_2 fun α β =>
      ⟨(hμ α β).1, by rw [quadratic_form_gamma_determinant n S M α β _ _ (ratio_le_sum_cross j) (ratio_le_sum_cross i), (hμ α β).2]; simp only [DFunLike.coe_fn_eq]⟩
    rw [← e] at hf
    exact moment_density_extension.affine_set pair_zero_eq_eq hf le
  simpa using this
end derivation_frame_existence.spectral_sl2_analytic
