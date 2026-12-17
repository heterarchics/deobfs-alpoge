module
public import Proofs.witt_frobenius_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
namespace height_shift_additivity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem height_predicate_shift_additivity (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : grid_index_type dep) :
    max_fiber_cardinality p (fun l => τ l + δ) a = max_fiber_cardinality p τ a + δ * max_fiber_cardinality p 1 a := by
  simp only [max_fiber_cardinality, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end height_shift_additivity

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions in
theorem main_result_30 : filtration_shift_bound := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [mem_closed_sublevel_iff] at h1 h2 ⊢
  intro a ha
  have e1 : max_fiber_cardinality p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : max_fiber_cardinality p τ a ≤ γ := h2 a ha
  rw [height_shift_additivity.height_predicate_shift_additivity]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end bounded_height_framework
