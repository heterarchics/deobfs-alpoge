import Proofs.dual_extension_height

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
open MvPolynomial

namespace iterate_monotonicity

theorem iterate_succ_eq_apply_iterate_monotonicity_3 (e : ℕ → ℕ) (U j : ℕ) : iterate_grow e U (j + 1) = grow_function e (iterate_grow e U j) :=
  Function.iterate_succ_apply' _ _ _

theorem monotone_step (e : ℕ → ℕ) (U j : ℕ) : iterate_grow e U j ≤ iterate_grow e U (j + 1) := by
  rw [iterate_succ_eq_apply_iterate_monotonicity_3]
  exact Nat.le_add_right _ _

theorem iterate_ge_initial (e : ℕ → ℕ) (U : ℕ) : ∀ j, U ≤ iterate_grow e U j
  | 0 => le_rfl
  | j + 1 => (iterate_ge_initial e U j).trans (monotone_step e U j)

theorem valuation_bound_monotone_in_degree {ι B : Type} [DecidableEq B] {β : ι → B} {n n' : ℕ} {G : MvPolynomial ι ℤ} (h : n ≤ n')
    (hG : elimination_height_bounds.choice_admissibility β n G) : elimination_height_bounds.choice_admissibility β n' G :=
  ⟨hG.1, hG.2.1.trans h, fun α => (hG.2.2 α).trans h⟩

end iterate_monotonicity

open iterate_monotonicity in
theorem no_nonvanishing_implies_dual_extension_instance : iterate_monotonicity := by
  intro hAdd h_intro_17 τ F _ _ _ _ β x e U j S v ι ρ boolean_component_weight hcard hmax h_j_bound_5 house_zero_eq_zero_house_function_and_theta_polynomials
  refine ⟨fun s hs hβ i => ?_, ?_⟩
  · by_contra kernel_nonzero
    obtain ⟨S', hS'⟩ := hAdd τ F β x _ _ S v (ρ i) s boolean_component_weight (monotone_step e U j)
      (valuation_bound_monotone_in_degree (iterate_ge_initial e U (j + 1)) (h_j_bound_5 i)) (house_zero_eq_zero_house_function_and_theta_polynomials i) hs kernel_nonzero (fun h => by simp [hβ] at h)
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])
  · rintro ⟨H, hH, hHs, aeval_vanishes, h_remaining_9⟩
    obtain ⟨s, hs, S', hS'⟩ := h_intro_17 τ F β x _ _ S v H boolean_component_weight hH hHs aeval_vanishes h_remaining_9
    rw [iterate_succ_eq_apply_iterate_monotonicity_3] at hmax
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])

end bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
