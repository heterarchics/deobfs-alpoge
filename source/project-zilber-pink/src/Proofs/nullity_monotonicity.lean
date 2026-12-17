import Proofs.witt_vector_approximation_4

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_3 (index_type_v1 zero_label entropy_bound_function scaled_k_pow8 shifted_ratio symm_tau_J_relations specialized_shifted_monomial_map witt_algebra_map degree_bound_with_growth)

namespace nullity_monotonicity

theorem null_monotone_in_index_nullity_monotonicity {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end nullity_monotonicity

theorem null_monotone_in_index_alias : nullity_monotonicity := by
  intro x_intro_var h_param_21 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' h_convolution_2 h_forall_b_y
  have key : ∀ j ≤ s, ∀ F ∈ Witt_null_submodule_construction p n k ρ u g τ γ j,
      ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (fun l => m ^ entropy_bound_function n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_ideal_membership_5⟩ := x_intro_var ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact h_param_21 ι s n k hn τ p (degree_bound_with_growth n k γ j) b hle m z' h_convolution_2
        (h_forall_b_y _ (nullity_monotonicity.null_monotone_in_index_nullity_monotonicity p _ n (scaled_k_pow8 k) _ _ _ _ (by omega : j + 1 ≤ s) h_ideal_membership_5))
  exact key s le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
