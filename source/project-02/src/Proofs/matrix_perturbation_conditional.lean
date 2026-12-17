import Proofs.valuation_log_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem matrix_perturbation_conditional_existence : matrix_perturbation_conditional := by
  intro T hR hF hG hM F K _ _ _ _ _ _ n C X s N g ν b l W e v₀ t κ hP hg h2 hW distributivity_eq hl hc he frame_derivative_formula ht hκ v_eval_ratio_eq hn
  obtain ⟨G, forcing_extension_product, G2⟩ := hG F K n C X s N g ν b l W hP hg h2 hW hl hc
  have a₀ : weighted_homogeneous_support_condition v₀ l := ⟨frame_derivative_formula, t, ht, v_eval_ratio_eq⟩
  obtain ⟨β₀, hβ₀⟩ := T.entropy_admissibility_2 dual_algebraic_closure_Q v₀ (nonarchimedean_absval_nat_le_one frame_derivative_formula)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → witt_congruence_pair v₀ X b w f δ →
      witt_congruence_pair v₀ X b w f' δ' → (∀ j, C.is_fixed F (f j)) → (∀ j, C.is_fixed F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 shift_two_2 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1
        (show f' i ∈ Submodule.span dual_algebraic_closure_Q (.range f) by rw [n1.1, ← shift_two_2.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have exponential_size_bound := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have product_le_exponential := (shift_two_2.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → dual_algebraic_closure_Q) j • f' j = f' i by simp [Pi.single_apply]] at product_le_exponential
      rw [ha] at exponential_size_bound
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← v_eval_ratio_eq, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact exponential_size_bound.trans (mul_le_mul_of_nonneg_left (product_le_exponential.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (abs_val_single_le_one v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have norm_squared_bound : ∀ w ∈ W, witt_congruence_pair v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).of_target w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (norm_squared_bound w hw) (he w hw) (forcing_extension_product w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c hc => ?_⟩
  have good : ∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b W (map_4 e c) ν := fun v β frame_derivative_formula hβ => by
    refine hM K X s b hP.branch β W g ν G _ distributivity_eq (G2 v β frame_derivative_formula hβ) fun w hw => ?_
    obtain ⟨c', exponential_size_bound, product_le_exponential⟩ := co w hw _ _ 0 _ (zero_add _) (norm_squared_bound w hw) (hn w hw) (forcing_extension_product w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => β.map_sum_lt one_ne_zero fun j _ => ?_,
      fun i => ?_⟩
    · rw [← NNReal.coe_lt_one]
      change weight_function_sieve_bilinear_intersection_axioms β _ < 1
      rw [← hβ, frame_derivative_formula.uniformizer_valuation_lt_one, map_mul]
      refine (mul_le_mul_of_nonneg_left (exponential_size_bound j k) (apply_nonneg _ _)).trans_lt ?_
      rw [← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
      exact hc w hw i j
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← product_le_exponential]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  refine ⟨fun w hw h => ?_, good⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F dual_algebraic_closure_Q)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).of_target w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
