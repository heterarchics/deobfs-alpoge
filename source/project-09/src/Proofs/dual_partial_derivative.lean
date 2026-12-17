import Proofs.dual_extension_height

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
open MvPolynomial elimination_height_bounds

namespace dual_extension_implies_main

theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (hG : choice_admissibility β m G) : choice_admissibility β n G :=
  ⟨hG.1, hG.2.1.trans hmn, fun α => (hG.2.2 α).trans hmn⟩

theorem dual_partial_derivative_identity {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}
    {S : galois_descent_data_galois_descent_heights β x n} {v : τ → τ → F} (boolean_component_weight : S.Dual v) {s : τ} (hs : s ∉ S.D) {G : MvPolynomial τ ℤ}
    (hG : ∀ l ∈ G.vars, l ∉ S.D) :
    ∑ l, v s l * aeval x (pderiv l G) = aeval x (pderiv s G) := by
  rw [Finset.sum_eq_single s]
  · simp [(boolean_component_weight s hs).1 s hs]
  · intro l _ hls
    by_cases hl : l ∈ G.vars
    · simp [(boolean_component_weight s hs).1 l (hG l hl), Ne.symm hls]
    · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

end dual_extension_implies_main

open dual_extension_implies_main in
theorem dual_extension_property_holds : dual_extension_implies_main := by
  intro hAdd h_invariant_2 τ F _ _ _ _ β x N E S v H boolean_component_weight hH hHs h_generic hx
  obtain ⟨H', s, hs, vars_subset_s, h_prime_bound, hx', hd, hbase⟩ := h_invariant_2 τ F β x E H hH hHs hx
  have h_pow : s ∉ S.D := h_generic s hs
  refine ⟨s, h_pow, hAdd τ F β x N _ S v H' s boolean_component_weight (Nat.le_add_right _ _) (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 (Nat.le_add_left _ _) h_prime_bound) hx'
    h_pow ?_ hbase⟩
  rw [dual_partial_derivative_identity boolean_component_weight h_pow fun l hl => h_generic l (vars_subset_s hl)]
  exact hd

end bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
