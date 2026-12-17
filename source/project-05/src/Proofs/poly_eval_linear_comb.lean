import Proofs.shifted_poly_evaluation

noncomputable section

namespace bounded_height_framework.derivation_interpolation_data.main_development

open MvPolynomial

namespace zero_equivalence_property

variable {F τ : Type} [Field F]

theorem eval_eq_evaluated {Λ : Set τ} (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → F) :
    eval t (log_deriv_pairing s z y b a) = s.gen_element_of_index_schanuel_main_existence a b z (fun l => ∑ j, t j * y j l) := by
  classical
  unfold log_deriv_pairing auxiliary_polynomial_data_height_bound_growth_functions.gen_element_of_index_schanuel_main_existence
  rw [← coe_aeval_eq_eval]
  change aeval t (aeval _ _) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem linear_combination_preserved {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, busemann_retraction_structure ρ z (y j)) (t : Fin q → F) : busemann_retraction_structure ρ z (fun l => ∑ j, t j * y j l) := by
  intro i
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hy j i, mul_zero]

end zero_equivalence_property

open zero_equivalence_property in
theorem polynomial_evaluation_base_independence : zero_equivalence_property := by
  intro F ι τ _ _ _ Λ ρ s z q y hs hy b b' a
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro t
  simp only [map_mul, map_pow, eval_C, eval_eq_evaluated]
  exact hs.glue _ (linear_combination_preserved ρ z y hy t) a b b'

end bounded_height_framework.derivation_interpolation_data.main_development
