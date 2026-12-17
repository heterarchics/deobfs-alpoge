import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

theorem main_result_186 : bounded_difference_implies_monomial_key := by
  intro greedy_orthogonal_outside r
  obtain ⟨κ, hκ, h⟩ := greedy_orthogonal_outside r
  refine ⟨2 * (r + 1) * κ, by positivity, fun G _ C valuation_subring_integrality_condition_def l X w P hP N hN H hH c hc he hs => ?_⟩
  have co := w.toconvex_cone_data
  obtain ⟨A, hA, k, hk, h1, h2⟩ := h G C valuation_subring_integrality_condition_def l X w P hP N hN c hc he
  have h3 := w.hom A hA H hH 1 k one_pos hk
  simp only [one_smul, Nat.cast_one, one_pow, one_mul] at h3
  have h4 : 2 * (r + 1) * (k * l A H) ≤ l A A := le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left (hs A hA) k.cast_nonneg]) hκ
  obtain ⟨n, hn, h5, -⟩ := w.atom_2 A hA _ (co.convex_set_nat_smul_mem hH hk) 0 le_rfl (by rw [h3]; linarith [w.pos A hA A hA]) 1
  exact ⟨n * k, by positivity, by convert co.add_closed _ (co.convex_set_nat_smul_mem_all h1 n) _ h5 using 1; module⟩

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
