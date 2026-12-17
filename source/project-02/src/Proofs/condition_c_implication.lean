import Proofs.trinomial_root_bounds

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

theorem condition_c_theorem : condition_c_implication := by
  rintro weighted_monomial_function d hd ⟨e, rfl⟩
  obtain ⟨B, hB, h⟩ := weighted_monomial_function e (by omega)
  have hB0 : 0 < B := by linarith
  refine ⟨B * (B * 2), fun M => ?_⟩
  obtain ⟨t, f, ht, hm, total_coeff_degree, -, -, ideal_restriction_norm_bound, bound_monotone_exponent, α, hα, β, hβ, has_good_limit_3, hβα⟩ := h (B * M)
  refine ⟨f, hm, total_coeff_degree, le_of_mul_le_mul_left (ht.trans ideal_restriction_norm_bound) hB0, α, hα, β, hβ, bound_monotone_exponent.trans ?_⟩
  have h1 : ‖α‖ ≤ 2 * ‖α - β‖ := by linarith [norm_sub_norm_le α β]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (has_good_limit_3.trans (mul_le_mul_of_nonneg_left h1 hB0.le)) hB0.le

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
