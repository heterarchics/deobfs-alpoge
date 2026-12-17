module
public import Proofs.place_polynomial_evaluation_bound
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
open NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding

variable {G : ℕ → ℕ}

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (growth_hierarchy_axioms_holds G hG).2.2.2.1 i j b b' hij hb

theorem iterate_bound_under_domination {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h1 := (growth_hierarchy_axioms_holds G left_kernel_of_one_minus_eps.1).2.2.2.2.2.2.2.2.1 1 (by norm_num) b
  rw [pow_one] at h1
  have h2 : iterated_99_composition G b ≤ G' b := by simpa using left_kernel_of_one_minus_eps.2 b
  exact ((iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 hi le_rfl).trans h1).trans h2

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {m m' : ℕ} (h : bounded_dependence_with_constant m y x)
    (hm : m ≤ m') : bounded_dependence_with_constant m' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hm, hb.2.trans (Nat.pow_le_pow_right two_pos hm)⟩, he⟩

private theorem iterate_closure_under_ops_iterated_approximation_valuations (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ 2 ^ x ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (growth_hierarchy_axioms_holds G hG).2.2.2.2.1 i b x y hx hy
  exact ⟨h1, h2, h3, h4⟩

private theorem lift (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij le_rfl)

private theorem small (hG : good_function_structure_probabilistic_independence_bounds G) {b x : ℕ} (hx : x ≤ b ∨ x ≤ 10 ^ 9) : x ≤ G^[3] b := by
  rcases hx with hx | hx
  · exact hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG (i := 0) (by norm_num) le_rfl)
  · have := (growth_hierarchy_axioms_holds G hG).2.2.2.2.2.1 b
    omega

theorem polynomial_exponential_bound_by_twenty_iterates (hG : good_function_structure_probabilistic_independence_bounds G) {g r n P : ℕ} (hr : r + 1 ≤ g) (hn : n ≤ g) (hP : P ≤ G^[3] g) :
    (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[20] g := by
  have a1 : r + 1 ≤ G^[3] g := small hG (Or.inl hr)
  have one : 1 ≤ G^[3] g := small hG (Or.inr (by norm_num))
  have a2 : r + 2 ≤ G^[4] g := (iterate_closure_under_ops_iterated_approximation_valuations hG a1 one).1
  have a3 : 2 ^ (r + 1) ≤ G^[4] g := (iterate_closure_under_ops_iterated_approximation_valuations hG a1 one).2.2.2
  have a_le_t_minus_invR_times_J_with_Q : n ≤ G^[4] g := lift hG (small hG (Or.inl hn)) (by norm_num)
  have ackermann_bound_by_A : P + 1 ≤ G^[4] g := (iterate_closure_under_ops_iterated_approximation_valuations hG hP one).1
  have exponential_size_bound : (r + 2) ^ n ≤ G^[5] g := (iterate_closure_under_ops_iterated_approximation_valuations hG a2 a_le_t_minus_invR_times_J_with_Q).2.2.1
  have product_le_exponential : (r + 1) * 2 ^ (r + 1) ≤ G^[5] g := (iterate_closure_under_ops_iterated_approximation_valuations hG (lift hG a1 (by norm_num)) a3).2.1
  have card_le_two_pow_threshold : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n ≤ G^[6] g := (iterate_closure_under_ops_iterated_approximation_valuations hG product_le_exponential exponential_size_bound).2.1
  have complex_expression_le_bound : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[7] g :=
    (iterate_closure_under_ops_iterated_approximation_valuations hG card_le_two_pow_threshold (lift hG ackermann_bound_by_A (by norm_num))).2.1
  exact lift hG complex_expression_le_bound (by norm_num)

theorem quadratic_bound_by_five_iterates (hG : good_function_structure_probabilistic_independence_bounds G) {g n : ℕ} (hn : n ≤ g) : 4 * (n * g) ≤ G^[5] g := by
  have a : n * g ≤ G^[4] g := (iterate_closure_under_ops_iterated_approximation_valuations hG (small hG (Or.inl hn)) (small hG (Or.inl le_rfl))).2.1
  exact (iterate_closure_under_ops_iterated_approximation_valuations hG (lift hG (small hG (Or.inr (by norm_num))) (by norm_num)) a).2.1

theorem cubic_bound_by_eight_iterates (hG : good_function_structure_probabilistic_independence_bounds G) {g n d : ℕ} (hn : n ≤ g) :
    2 * (d * (n * (g + 1 + g))) ≤ G^[8] (g + d) := by
  have hg : g ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hd : d ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hn' : n ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have one : 1 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have two : 2 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have c1 : g + 1 ≤ G^[4] (g + d) := (iterate_closure_under_ops_iterated_approximation_valuations hG hg one).1
  have c2 : g + 1 + g ≤ G^[5] (g + d) := (iterate_closure_under_ops_iterated_approximation_valuations hG c1 (lift hG hg (by norm_num))).1
  have matrix_divisibility_implies_subspace_preservation : n * (g + 1 + g) ≤ G^[6] (g + d) := (iterate_closure_under_ops_iterated_approximation_valuations hG (lift hG hn' (by norm_num)) c2).2.1
  have four_element_fin_vector : d * (n * (g + 1 + g)) ≤ G^[7] (g + d) := (iterate_closure_under_ops_iterated_approximation_valuations hG (lift hG hd (by norm_num)) matrix_divisibility_implies_subspace_preservation).2.1
  exact (iterate_closure_under_ops_iterated_approximation_valuations hG (lift hG two (by norm_num)) four_element_fin_vector).2.1

theorem log_of_product_equals_sum_posLog {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    Real.log (max_one_abs_val_prod w c) = ∑ j, Real.posLog (w (c j)) := by
  unfold max_one_abs_val_prod
  rw [Real.log_prod fun j _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun j _ => (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm

theorem product_formula_log_height_iterated_approximation_valuations {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max_one_abs_val_prod v.1 c) +
      ∑ᶠ w : FinitePlace F, Real.log (max_one_abs_val_prod w.1 c) = ∑ j, logHeight₁ (c j) := by
  simp_rw [log_of_product_equals_sum_posLog, Finset.mul_sum]
  have hfin : ∀ j ∈ (Finset.univ : Finset γ),
      (Function.support fun w : FinitePlace F => Real.posLog (w.1 (c j))).Finite := by
    intro j _
    by_cases hc : c j = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      simp [hc]
    · refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw h1 => hw ?_
      have h_coeff_eq_11 : w (c j) = 1 := h1
      simp [FinitePlace.coe_apply] at h_coeff_eq_11 ⊢
      simp [h_coeff_eq_11]
  rw [finsum_sum_comm _ _ hfin, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [NumberField.logHeight₁_eq]
  rfl

end valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
