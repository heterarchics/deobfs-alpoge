import Proofs.polynomial_basis_decomposition
import Proofs.polynomial_coeff_annihilation
import Proofs.separable_specialization
import Proofs.root_specialization_bijection

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem discriminant_and_separability_holds : discriminant_and_separability := by
  intro A γ k φ f hA hk hφ hf
  obtain ⟨n, b, -, hb⟩ := existence_of_n_and_b hA hk hφ hf
  obtain ⟨c, hc⟩ := hb.exists_coeff_annihilation hk hφ hf
  exact ⟨⟨b, hb⟩, ⟨c, hc, fun c' hc' => coeff_uniqueness hφ hf hc' hc⟩, hb.weighted_finsupp_set_finite, fun d u hu =>
    ⟨separable_cofinite_from_conditions hk hφ hf hu, fun T => ⟨F_T_monic hk u T, transformed_poly_degree hk u T, hb.bijection_on_separable_roots hk hφ hf hu⟩⟩⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
