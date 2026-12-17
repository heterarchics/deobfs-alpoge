import Proofs.effective_nullstellensatz_induction
import Proofs.homogeneous_ideal_decomposition
import Proofs.jacobian_submatrix_determinant
set_option autoImplicit false

namespace ideal_saturation_main_theorems.F
open MvPolynomial
theorem bivariate_polynomial_substitution : base_hypotheses_structure → matrix_split_data := fun o N c k J _ _ _ G x hI sum_is_type_fn hx => by
  obtain ⟨P, a, b, d, e, r, t, w⟩ := projective_three_points.from_avg hI (fun y residual_vector hy => by
    obtain ⟨ι, κ, h, h1, h2⟩ := sum_is_type_fn k (RingHom.id k) y ⟨residual_vector, hy⟩
    rw [eval₂_mul] at h2
    obtain ⟨P, p, q⟩ := o.prime_ideal_existence N c k (G ∘ ι) κ y (fun i => hy _ (Ideal.subset_span ⟨ι i, rfl⟩)) (right_ne_zero_of_mul h2)
    exact ⟨P, p, fun f => (q f).trans ⟨fun ⟨g, u, v⟩ => ⟨g, u, Ideal.span_mono (Set.range_comp_subset_range ι G) v⟩,
      fun ⟨g, u, v⟩ => ⟨h * g, (map_mul (eval y) h g).trans_ne (mul_ne_zero (left_ne_zero_of_mul h2) u), by rw [mul_assoc]; exact height_bound_thue_siegel.scalar_times_span_element_in_ideal h1 v⟩⟩⟩) hx.1 hx.2
  exact ⟨P, a, b, d, e, r, t, fun l => ⟨(w l).1, (w l).2.1, fun f m _ => ⟨0, Ideal.mul_mem_left _ _ ((w l).2.2 f m)⟩⟩⟩
end ideal_saturation_main_theorems.F
