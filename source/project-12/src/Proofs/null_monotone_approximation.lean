import Proofs.witt_vector_weight_filtration_2

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem null_monotone_in_index_witt_vector_weight_filtration {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

theorem exists_solution_mod_pn_coprime {α : Type} (q p n : ℕ) (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q) (y : α → ℤ) (e : α → ℕ) :
    ∃ y' : α → ℤ, congruence_modulus_condition q ((p : ℤ) ^ n) y e y' := by
  have hpq' : ¬ p ∣ q := fun h => hpq (by exact_mod_cast h)
  have hc : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq')
  choose a b hab using fun l => (hc.symm.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

theorem main_approximation_and_vanishing_imply_result : main_theorem_implication_witt_vector_weight_filtration := by
  intro hKc contrapositive_vanishing_witt_vector ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs diophantine_condition J z ρ u g τ γ q left_kernel_of_one_minus_eps hH p _ hpq h_forall_b_y
  obtain ⟨z', hz'⟩ := exists_solution_mod_pn_coprime q p n (Fact.out) hpq (y' n k q J z u) (e' n k q J τ z u)
  have key : ∀ j ≤ s, ∀ F ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
      (fun i => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)) τ γ
      (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) j,
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_ideal_membership⟩ :=
        hKc ι κ φ n s k hn hι hκ hφ hnk hs diophantine_condition J z ρ u g τ γ left_kernel_of_one_minus_eps hH p j (by omega) b hb
      exact contrapositive_vanishing_witt_vector ι φ n s k hn J z u τ q p hpq (degree_bound_with_growth n k γ j) b hle z' hz'
        (h_forall_b_y z' hz' _ (null_monotone_in_index_witt_vector_weight_filtration p _ n (scaled_k_pow8 k) _ _ _ _ (by omega : j + 1 ≤ s) h_ideal_membership))
  exact key s le_rfl

end bounded_height_framework.E.diophantine_approximation_main_5
