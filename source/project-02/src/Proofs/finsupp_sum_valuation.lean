import Proofs.span_valuation_bound
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem finsupp_add_single_sum_valuation_module_main_theorems {J : Type} [Fintype J] (α : J →₀ ℕ) (j : J) :
    ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem prop_implication_chain_c_valuation_module_main_theorems_2 : prop_implication_chain_c_valuation_module_main_theorems_3 := by
  intro _ h_prime_sum_bounded h_extra_35 h_integrality_bounds h_piecewise h_intro_40 h_eval_formulas L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S R hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_integrality_bounds L Ω K t x ht hx B hB F y hy
  choose period_matrix_col0 between_points_inequality q q_bracket_bound pm_identity using hW
  have n0 := (period_matrix_col0 j₀).1
  obtain ⟨T, hT⟩ : ∃ T : J ⊕ J → Finset F, T = Sum.elim S R := ⟨_, rfl⟩
  have hW : ∀ j, field_setup Ω S₀ (T j) := by rintro (j | j) <;> simp [hT, period_matrix_col0, between_points_inequality]
  have z_j_not_in_T : ∀ j, finset_nontrivial (T j) := fun j => (hW j).2.1
  obtain ⟨C, h_span_ideal⟩ := h_piecewise L Ω K t x ht hx B hB F y hy _ S₀ T hW
  have up : ∀ β a, compatibility_condition_extension_data_boundedness L t y B (line_chart F (tag_of K S₀ T β)) (fun _ : Unit => tag_of K S₀ T β) a → ∀ γ,
      compatibility_condition_extension_data_boundedness L t y B (line_chart F (tag_of K S₀ T (β + γ))) (fun _ : Unit => tag_of K S₀ T (β + γ)) (a + C * ∑ i, (γ i : ℝ)) := by
    intro β a h γ
    induction γ using finsupp_induction with
    | h0 => simpa using h
    | h γ j ih =>
      obtain ⟨ν, U, h1, h2, h3⟩ := ih
      obtain ⟨c, s, hs, k⟩ := h_span_ideal j
      rw [← add_assoc]
      obtain ⟨ν', U', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h_prime_sum_bounded L Ω t ht F ν U (LinearMap.mulLeft Ω s)
        (cross_product_finset S₀ T (β + γ + Finsupp.single j 1)) h1.1
      have hI : bounded_to_subring (line_chart F (tag_of K S₀ T (β + γ + Finsupp.single j 1))) ν' U' := ⟨a1, fun b V hV ψ hψ hn => by
        obtain ⟨φ, m1, double_poly_map, e, implication_chain_7, rfl⟩ := a_le_t_minus_invR_times_J_with_Q b ψ hψ hn
        refine (norm_is_integral_smooth (Ω := Ω) _ V).2.1 _ ?_ _
          ((norm_is_integral_smooth _).growth_bound_finset_sum hV implication_chain_7 fun s hs => element_in_valuation_subring_valuation_module_main_theorems n0 z_j_not_in_T _ hV.over hs)
        have galois_division_valuation : V.valuation (algebraMap F K φ) ≤ weight_function_sieve_bilinear_intersection_axioms (tag_of K S₀ T (β + γ)) V := h1.2 b V hV φ m1 double_poly_map
        have transfer_integral_closure : V.valuation (algebraMap F K s) ≤ weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (T j)) V := by
          rw [hs, map_sum]
          refine V.valuation.map_sum_le fun r _ => ?_
          rw [map_mul, map_mul, card_le_pow_self, ← IsScalarTower.algebraMap_apply]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hV.over _))).trans (valuation_of_element_le_integral_closure (z_j_not_in_T j) V r.2)
        change V.valuation (algebraMap F K (s * φ)) ≤ weight_function_sieve_bilinear_intersection_axioms _ V
        rw [tail_sum_recursion, S_bound_add_le_shift, map_mul, map_mul, mul_comm]
        exact mul_le_mul' galois_division_valuation transfer_integral_closure⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3
      obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := k _ _ rfl ν ν' U U' h1 h2 hI a2 a3
      refine ⟨ν', U', hI, by simpa using ceiling_quotient_formula, ?_⟩
      rw [finsupp_add_single_sum_valuation_module_main_theorems]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => ((q j).length : ℝ)).bddAbove
  have ex : ∀ α : J →₀ ℕ, ∃ (β γ : J ⊕ J →₀ ℕ) (z : List F), tag_of K S₀ T β = tag_of K S₀ S α ∧
      ∑ i, (γ i : ℝ) = ∑ i, (α i : ℝ) ∧ list_not_in_image Ω z ∧ (z.length : ℝ) ≤ n * ∑ i, (α i : ℝ) ∧
      equivalent_characters L Ω (tag_of K S₀ T (β + γ)) (norm_of_finset K S₀ + (0 + list_norm_sum K z)) := fun α => by
    induction α using finsupp_induction with
    | h0 => exact ⟨0, 0, [], by simp [tag_of, mono], by simp, by simp [list_not_in_image], by simp, fun V _ => by
        simp [tag_of, mono, valuation_list_nil_zero]⟩
    | h α j ih =>
      obtain ⟨β, γ, z, e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq⟩ := ih
      refine ⟨β + Finsupp.single (.inl j) 1, γ + Finsupp.single (.inr j) 1, z ++ q j, ?_, ?_, fun u hu => ?_, ?_,
        fun V hV => ?_⟩
      · rw [tail_sum_recursion, tail_sum_recursion, e1, hT]; rfl
      · rw [finsupp_add_single_sum_valuation_module_main_theorems, finsupp_add_single_sum_valuation_module_main_theorems, e2]
      · exact (List.mem_append.mp hu).elim (eval_one_neg_three_sum_twelve u) (q_bracket_bound j u)
      · rw [finsupp_add_single_sum_valuation_module_main_theorems, List.length_append]
        push_cast
        linarith [hn ⟨j, rfl⟩]
      · rw [← add_assoc, add_right_comm β, tail_sum_recursion, tail_sum_recursion, add_assoc, S_bound_add_le_shift, eval_zero_neg_poly_eq_t_minus_three_sq V hV, valuation_list_append, hT,
          Sum.elim_inl, Sum.elim_inr, ← pm_identity j V hV, ← S_bound_add_le_shift]
        congr 1; abel
  have hP : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B (norm_of_finset K S₀ + 0) := by simpa [tag_of, mono] using local_bound_for_weighted_sum h_extra_35 hL hW (.inl j₀) 0
  obtain ⟨C', hC'⟩ := h_eval_formulas L Ω K t x ht hx B hB F y hy _ y hP (algebraic_over_omega hx hy)
  refine ⟨max (C + n) (C' - scaled_finrank_bilinear_form Ω y B (norm_of_finset K S₀) (norm_of_finset K S₀) / 2), fun α ν U hI hr => ?_⟩
  obtain ⟨β, γ, z, e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq⟩ := ex α
  obtain ⟨ν₁, U₁, h1, h2, h3⟩ := up β (scaled_finrank_bilinear_form Ω y B (tag_of K S₀ S α) (tag_of K S₀ S α) / 2 - volume_of_submodule ν U)
    ⟨ν, U, e1 ▸ hI, by simpa [e1] using hr, by simp [e1]⟩ γ
  obtain ⟨ν₂, U₂, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h_intro_40 L Ω K t x ht hx B hB F y hy F Unit _ _ (norm_add_decomposition (norm_of_finset K S₀)) z 0 _ trivial eval_one_neg_three_sum_twelve
    (fun _ => hP) ⟨ν₁, U₁, h1.T_r_determine_point eval_zero_neg_poly_eq_t_minus_three_sq, by simpa only [eval_zero_neg_poly_eq_t_minus_three_sq.valuation_eventually_max.threshold_count hB] using h2, by
      simpa only [eval_zero_neg_poly_eq_t_minus_three_sq.valuation_eventually_max.scaled_finrank_bilinear_form hB eval_zero_neg_poly_eq_t_minus_three_sq.valuation_eventually_max] using h3⟩
  have pair_four_eq_neg_2 := hC' 0 ν₂ U₂ (by simpa using ceiling_quotient_formula) (by simpa using degree_formula_local_embedding_approximation)
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero, e2, Nat.cast_zero, zero_mul, zero_add] at unit_shift_lemma pair_four_eq_neg_2
  have s0 : 0 ≤ ∑ i, (α i : ℝ) := by positivity
  nlinarith [le_max_right (C + n) (C' - scaled_finrank_bilinear_form Ω y B (norm_of_finset K S₀) (norm_of_finset K S₀) / 2),
    mul_le_mul_of_nonneg_right (le_max_left (C + n) (C' - scaled_finrank_bilinear_form Ω y B (norm_of_finset K S₀) (norm_of_finset K S₀) / 2)) s0]

end bounded_height_framework.scheme_height_bounds.integral_element_structure
