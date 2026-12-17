import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem axioms_step_to_global_bound : base_implies_global_bound := by
  intro hP hM hN hS hG hL L Ω F _ _ _ _ _ _ t ht hg C hg' hV p hp h_mul_le_mul_15
  obtain ⟨hka, hde, h_decomp_12, -⟩ := hN L Ω F t ht hg C
  obtain ⟨-, -, total_coeff_degree⟩ := hM L Ω F t ht hg C
  obtain ⟨-, θ, -, -, hs, -⟩ := hP Ω F C.X
  obtain ⟨j, hj, c, hc, hF⟩ := hS Ω F C.X (hs hV) (10 ^ 6) (by omega)
  suffices h : step_mean p ≤ (1 + 1 / 1000) * C.scaled_la_minus_delta by linarith [div_nonneg hde (by norm_num : (0 : ℝ) ≤ 1000)]
  refine hL (step_mean p) C.scaled_la_minus_delta C.la (4 * genus_2 Ω F ^ 2) j c hka hj fun ε hε => ?_
  obtain ⟨c', hc'⟩ := h_decomp_12 ε hε
  refine ⟨2 * |c'|, fun n => ?_⟩
  refine (hG L Ω F t ht hg C p hp h_mul_le_mul_15 (12 * n + c) (12 * n + 24) (n * j) _ _ (by omega) (by omega) (hF n)
    (hc' _ (by push_cast; omega)) (hc' _ (by push_cast; omega))).trans (add_le_add (le_of_eq ?_) ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [total_coeff_degree _ (by push_cast; omega)]
    push_cast
    ring
  · push_cast
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · have : (0 : ℝ) ≤ ε * (24 * n + c + 24) := by positivity
      nlinarith [neg_abs_le c']
    · nlinarith [le_abs_self c']

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
