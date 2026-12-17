import Proofs.witt_vector_approximation_4

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 zero_label sum_lo_sq_times scaled_k_pow8 shifted_ratio real_weight_function_witt_vector_weight_filtration specialized_shifted_monomial_map witt_algebra_map degree_bound_with_growth)

namespace nullity_monotonicity

theorem null_monotone_in_index_nullity_monotonicity {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end nullity_monotonicity

theorem null_monotone_in_index_alias : nullity_monotonicity := by
  intro x_intro_var h_param_11 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' h_convolution_2 h_forall_b_y
  have key : ∀ j ≤ s, ∀ F ∈ Witt_null_submodule_construction p n k ρ u g τ γ j,
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (fun l => m ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_ideal_membership_2⟩ := x_intro_var ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact h_param_11 ι s n k hn τ p (degree_bound_with_growth n k γ j) b hle m z' h_convolution_2
        (h_forall_b_y _ (nullity_monotonicity.null_monotone_in_index_nullity_monotonicity p _ n (scaled_k_pow8 k) _ _ _ _ (by omega : j + 1 ≤ s) h_ideal_membership_2))
  exact key s le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
