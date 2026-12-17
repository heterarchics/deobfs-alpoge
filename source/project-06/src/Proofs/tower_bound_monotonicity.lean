import Proofs.height_bound_statements

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open bounded_height_framework.V bounded_height_framework.algebraic_number_theory_minkowski NumberField

namespace tower_bound_monotonicity

theorem monotone_in_Q_of {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : nonzero_element_reduction_property F ι κ n s k Q J) (hQ : Q ≤ Q₁) : nonzero_element_reduction_property F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (height_bound_monomial_system.height_nonneg_height_bounds_and_polynomial_evaluation _)).trans ((h2 i).1.2 a)

theorem holds_for_tower_bound_monotonicity (B : ℕ → ℕ) : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds (tower_base_function B) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold tower_base_function
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem B_bounded_by (B : ℕ → ℕ) (k : ℕ) : B k ≤ tower_base_function B k := by
  unfold tower_base_function
  exact (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ k)).trans
    (Nat.le_add_left _ _)

end tower_bound_monotonicity

open tower_bound_monotonicity in
theorem fst_of_fin_prod : tower_bound_monotonicity := by
  intro hL B hB
  refine ⟨holds_for_tower_bound_monotonicity B, ?_⟩
  intro F _ _ ι κ _ _ n s k J h1 h2 h3 h4 h5 left_kernel_of_one_minus_eps
  have hk := B_bounded_by B k
  exact monotone_in_Q_of (hB F ι κ n s k J h1 h2 h3 h4 h5 (((hL F).2.1 _ _ hk).trans left_kernel_of_one_minus_eps)) hk

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
