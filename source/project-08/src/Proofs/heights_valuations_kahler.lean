module
public import Proofs.iterated_derivation_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨hA₁, hA₂⟩, h_l1_norm_height, h_chart_def, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA₁.trans hg, fun i => (hA₂ i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_chart_def i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem ht_zero_eq_zero_height_growth_bounds_4 : ht (0 : F) = 0 := by
  unfold ht
  simp

private theorem ht_one_eq_zero_height_growth_bounds_4 : ht (1 : F) = 0 := by
  unfold ht
  simp

private theorem ht_coeff_one_le {H : ℝ} (hH : 0 ≤ H) (j : ℕ) : ht ((1 : F[X]).coeff j) ≤ H := by
  rw [coeff_one]
  split_ifs <;> simp [ht_zero_eq_zero_height_growth_bounds_4, ht_one_eq_zero_height_growth_bounds_4, hH]

private theorem zero_converges_to_zero (t y : K) (g : ℕ) {H : ℝ} (hH : 0 ≤ H) : homogeneous_eval_membership_relation F t y g H 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp,
    fun i j => by simp [ht_zero_eq_zero_height_growth_bounds_4, hH], ht_coeff_one_le hH, by simp⟩

private theorem aeval_heights_valuations_kahler (t y : K) (r : F[X]) {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hr : r.natDegree ≤ g) (hrc : ∀ j, ht (r.coeff j) ≤ H) : homogeneous_eval_membership_relation F t y g H (aeval t r) := by
  refine ⟨C r, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    ht_coeff_one_le hH, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hr]
  · rw [coeff_C]
    split_ifs
    · exact hrc j
    · simp [ht_zero_eq_zero_height_growth_bounds_4, hH]

private theorem rational (t y : K) (Δ : F[X]) (hΔ : Δ ≠ 0) (i j : ℕ) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hi : i ≤ g) (hj : j ≤ g) (hypothesis_ref : Δ.natDegree ≤ g)
    (h_extra_4 : ∀ k, ht (Δ.coeff k) ≤ H) : homogeneous_eval_membership_relation F t y g H (t ^ i * y ^ j / aeval t Δ) := by
  by_cases h0 : aeval t Δ = 0
  · rw [h0, div_zero]
    exact ⟨0, Δ, hΔ, ⟨by simp, fun k => by simp⟩, hypothesis_ref, fun k l => by simp [ht_zero_eq_zero_height_growth_bounds_4, hH], h_extra_4,
      by simp⟩
  · refine ⟨monomial j (monomial i 1), Δ, hΔ, ⟨(natDegree_monomial_le _).trans hj, fun k => ?_⟩,
      hypothesis_ref, fun k l => ?_, h_extra_4, ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact (natDegree_monomial_le _).trans hi
      · simp
    · rw [coeff_monomial]
      split_ifs
      · rw [coeff_monomial]
        split_ifs <;> simp [ht_zero_eq_zero_height_growth_bounds_4, ht_one_eq_zero_height_growth_bounds_4, hH]
      · simp [ht_zero_eq_zero_height_growth_bounds_4, hH]
    · rw [eval₂_monomial]
      field_simp
      simp [mul_comm]

private theorem iterate_gt_succ {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 1 ≤ G b :=
  ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem iterate_mul_le_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (c : ℕ) : G c * (1 + c) ≤ G (G c) := by
  have h1 := iterate_gt_succ hG c
  have h2 := hG.2 (G c)
  have h3 : (G c + 2) ^ 2 ≤ (G c + 2) ^ (G c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) {s s' : ℕ} (h : s ≤ s') :
    G^[s] g ≤ G^[s'] g :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (iterate_gt_succ hG b)) h g

private theorem iterate_pos {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ G^[s] g := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_left 1 _).trans (iterate_gt_succ hG _)

variable {G : ℕ → ℕ} {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}

private theorem valuation_preserved_under_iterate_monotone (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {s s' : ℕ} (h : s ≤ s') {f : K}
    (hf : homogeneous_eval_membership_relation F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    homogeneous_eval_membership_relation F t y (G^[s'] g) (G^[s'] g * (1 + H)) f := by
  have hle := iterate_monotone_teichmuller_lift_construction_3 hG g h
  exact condition_monotone_in_parameters hf hle (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith))

private theorem valuation_closed_under_ring_ops_at_step_plus_two (hG : good_function_structure_probabilistic_independence_bounds G) (hL : main_theorem_statement_heights_valuations_kahler G) (hP : entropy_axioms_full P t y) (hD : D t = 1)
    (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : bounded_level_bound P ≤ H) (h_alg_indep_apply : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) {a b : K}
    (ha : homogeneous_eval_membership_relation F t y (G^[s] g) (G^[s] g * (1 + H)) a)
    (hb : homogeneous_eval_membership_relation F t y (G^[s] g) (G^[s] g * (1 + H)) b) (f : K)
    (hf : f = a + b ∨ f = a * b ∨ f = D a) :
    homogeneous_eval_membership_relation F t y (G^[s + 2] g) (G^[s + 2] g * (1 + H)) f := by
  have e2 : G^[s + 2] g = G (G (G^[s] g)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e2]
  have alg_elem_in_bot_over_alg_closed : g ≤ G^[s] g := iterate_monotone_teichmuller_lift_construction_3 hG g (Nat.zero_le s)
  have hc1 : (1 : ℝ) ≤ G^[s] g := by exact_mod_cast iterate_pos hG g hs
  have h_deriv_degree_le : bounded_bivariate_polynomial P (G^[s] g) := ⟨total_coeff_degree.1.trans alg_elem_in_bot_over_alg_closed, fun i => (total_coeff_degree.2 i).trans alg_elem_in_bot_over_alg_closed⟩
  have h_apply_9 : bounded_level_bound P ≤ G^[s] g * (1 + H) := by nlinarith
  have key := ((hL F K P t y D (G^[s] g) (G^[s] g * (1 + H)) hP hD h_deriv_degree_le h_apply_9).2 a b ha hb).1 f
    (by rcases hf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  refine condition_monotone_in_parameters key ((Nat.le_succ _).trans (iterate_gt_succ hG _)) ?_
  have hm : ((G (G^[s] g) : ℕ) : ℝ) * (1 + (G^[s] g : ℝ)) ≤ (G (G (G^[s] g)) : ℝ) := by
    exact_mod_cast iterate_mul_le_iterate hG (G^[s] g)
  have h_continuous_on_2 : (0 : ℝ) ≤ G (G^[s] g) := Nat.cast_nonneg _
  calc (G (G^[s] g) : ℝ) * (1 + G^[s] g * (1 + H))
      ≤ (G (G^[s] g) : ℝ) * ((1 + G^[s] g) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) h_continuous_on_2
    _ = ((G (G^[s] g) : ℝ) * (1 + G^[s] g)) * (1 + H) := by ring
    _ ≤ (G (G (G^[s] g)) : ℝ) * (1 + H) := mul_le_mul_of_nonneg_right hm (by linarith)

private theorem valuation_scalar_multiple_at_even_step (hG : good_function_structure_probabilistic_independence_bounds G) (hL : main_theorem_statement_heights_valuations_kahler G) (hP : entropy_axioms_full P t y)
    (hD : D t = 1) (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : bounded_level_bound P ≤ H) (h_alg_indep_apply : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s)
    {x : K} (hx : homogeneous_eval_membership_relation F t y (G^[s] g) (G^[s] g * (1 + H)) x) (k : ℕ) :
    homogeneous_eval_membership_relation F t y (G^[s + 2 * k] g) (G^[s + 2 * k] g * (1 + H)) ((k : K) * x) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact zero_converges_to_zero t y _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  | succ k ih =>
    have hx' := valuation_preserved_under_iterate_monotone hG h_alg_indep_apply (show s ≤ s + 2 * k by omega) hx
    have h := valuation_closed_under_ring_ops_at_step_plus_two (D := D) hG hL hP hD total_coeff_degree hH h_alg_indep_apply (s := s + 2 * k) (by omega) ih hx' _
      (Or.inl rfl)
    rw [show s + 2 * (k + 1) = s + 2 * k + 2 by ring]
    convert h using 1
    push_cast
    ring

private theorem valuation_polynomial_expression_at_shifted_iterate (hG : good_function_structure_probabilistic_independence_bounds G) (hL : main_theorem_statement_heights_valuations_kahler G) (hP : entropy_axioms_full P t y)
    (hD : D t = 1) (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : bounded_level_bound P ≤ H) (h_alg_indep_apply : 0 ≤ H) {r : F[X]}
    (hr : homogeneous_eval_membership_relation F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : homogeneous_eval_membership_relation F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {e i : ℕ}
    (he : e ≤ g) (hi : i ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : homogeneous_eval_membership_relation F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    homogeneous_eval_membership_relation F t y (G^[s + (2 * g + 6)] g) (G^[s + (2 * g + 6)] g * (1 + H))
      (modified_derivation_step D t r e i f) := by
  have hrs := valuation_preserved_under_iterate_monotone hG h_alg_indep_apply (show 4 ≤ s + 2 by omega) hr
  have h_zmod_reduction := valuation_preserved_under_iterate_monotone hG h_alg_indep_apply (show 4 ≤ s by omega) hr'
  have h1 := valuation_closed_under_ring_ops_at_step_plus_two hG hL hP hD total_coeff_degree hH h_alg_indep_apply (by omega) hf hf (D f) (Or.inr (Or.inr rfl))
  have h2 := valuation_closed_under_ring_ops_at_step_plus_two hG hL hP hD total_coeff_degree hH h_alg_indep_apply (s := s + 2) (by omega) hrs h1 _
    (Or.inr (Or.inl rfl))
  have h3 := valuation_scalar_multiple_at_even_step hG hL hP hD total_coeff_degree hH h_alg_indep_apply (s := s + 2 + 2) (by omega) h2 e
  have h4 := valuation_closed_under_ring_ops_at_step_plus_two hG hL hP hD total_coeff_degree hH h_alg_indep_apply (by omega) h_zmod_reduction hf _ (Or.inr (Or.inl rfl))
  have h5 := valuation_scalar_multiple_at_even_step hG hL hP hD total_coeff_degree hH h_alg_indep_apply (s := s + 2) (by omega) h4 i
  have h_g3_fixed := valuation_preserved_under_iterate_monotone hG h_alg_indep_apply (show s + 2 + 2 + 2 * e ≤ s + 2 * g + 4 by omega) h3
  have h_rank_bound := valuation_preserved_under_iterate_monotone hG h_alg_indep_apply (show s + 2 + 2 * i ≤ s + 2 * g + 4 by omega) h5
  have reduction_coordinate_height_dichotomy := valuation_closed_under_ring_ops_at_step_plus_two hG hL hP hD total_coeff_degree hH h_alg_indep_apply (by omega) h_g3_fixed h_rank_bound _ (Or.inl rfl)
  rw [show s + (2 * g + 6) = s + 2 * g + 4 + 2 by ring]
  exact reduction_coordinate_height_dichotomy

private theorem valuation_repeated_polynomial_expression (hG : good_function_structure_probabilistic_independence_bounds G) (hL : main_theorem_statement_heights_valuations_kahler G) (hP : entropy_axioms_full P t y)
    (hD : D t = 1) (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : bounded_level_bound P ≤ H) (h_alg_indep_apply : 0 ≤ H) {r : F[X]}
    (hr : homogeneous_eval_membership_relation F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : homogeneous_eval_membership_relation F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {i : ℕ}
    (hi : i ≤ g) (n : ℕ) (hn : n ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : homogeneous_eval_membership_relation F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    homogeneous_eval_membership_relation F t y (G^[s + n * (2 * g + 6)] g) (G^[s + n * (2 * g + 6)] g * (1 + H))
      (iterated_derivation_composition_heights_valuations_kahler D t r i n f) := by
  induction n with
  | zero => simpa [iterated_derivation_composition_heights_valuations_kahler] using hf
  | succ n ih =>
    have h := valuation_polynomial_expression_at_shifted_iterate hG hL hP hD total_coeff_degree hH h_alg_indep_apply hr hr' (e := n + 1) hn hi
      (show 4 ≤ s + n * (2 * g + 6) by omega) (ih (by omega))
    rw [show s + (n + 1) * (2 * g + 6) = s + n * (2 * g + 6) + (2 * g + 6) by ring]
    exact h

private theorem valuation_doubly_repeated_polynomial_expression (hG : good_function_structure_probabilistic_independence_bounds G) (hL : main_theorem_statement_heights_valuations_kahler G) (hP : entropy_axioms_full P t y)
    (hD : D t = 1) (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : bounded_level_bound P ≤ H) (h_alg_indep_apply : 0 ≤ H) {r : F[X]}
    (hr : homogeneous_eval_membership_relation F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : homogeneous_eval_membership_relation F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {n : ℕ}
    (hn : n ≤ g) (M : ℕ) (hM : M ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : homogeneous_eval_membership_relation F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    homogeneous_eval_membership_relation F t y (G^[s + M * (n * (2 * g + 6))] g) (G^[s + M * (n * (2 * g + 6))] g * (1 + H))
      (double_iterated_derivation D t r n M f) := by
  induction M generalizing s f with
  | zero => simpa [double_iterated_derivation] using hf
  | succ M ih =>
    have h1 := valuation_repeated_polynomial_expression hG hL hP hD total_coeff_degree hH h_alg_indep_apply hr hr' (i := M + 1) hM n hn hs hf
    have h2 := ih (by omega) (show 4 ≤ s + n * (2 * g + 6) by omega) h1
    rw [show s + (M + 1) * (n * (2 * g + 6)) = s + n * (2 * g + 6) + M * (n * (2 * g + 6)) by
      ring]
    exact h2

theorem height_bound_for_basis_terms_heights_valuations_kahler_2 : height_bound_for_basis_terms_heights_valuations_kahler_3 := by
  intro G hG hL F K _ _ _ _ P t y r D g M H hP hD total_coeff_degree hH h_alg_indep_apply hΔ hypothesis_ref hrd hM h_extra_4 hrc i j hi hj
  have h_g4_le_a : g ≤ G^[4] g := iterate_monotone_teichmuller_lift_construction_3 hG g (Nat.zero_le 4)
  have h4 : 2 * g ≤ G^[4] g := by
    have h1 : G^[1] g ≤ G^[4] g := iterate_monotone_teichmuller_lift_construction_3 hG g (by omega)
    have h2 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Function.iterate_one] at h1
    nlinarith
  have hc1 : (1 : ℝ) ≤ G^[4] g := by exact_mod_cast iterate_pos hG g (by omega)
  have height_bound : H ≤ G^[4] g * (1 + H) := by nlinarith
  have h_finite_size : 0 ≤ G^[4] g * (1 + H) := by nlinarith
  have hbase := rational (F := F) t y P.discr hΔ i j h_finite_size (by omega)
    (by have := total_coeff_degree.1; omega) (hypothesis_ref.trans h_g4_le_a) (fun k => (h_extra_4 k).trans height_bound)
  have norm_inv_two_real_le_one : homogeneous_eval_membership_relation F t y (G^[2] g) (G^[2] g * (1 + H)) (aeval t r) := by
    have hg2 : g ≤ G^[2] g := iterate_monotone_teichmuller_lift_construction_3 hG g (Nat.zero_le 2)
    have norm_inv_two_complex_le_one : (1 : ℝ) ≤ G^[2] g := by exact_mod_cast iterate_pos hG g (by omega)
    exact aeval_heights_valuations_kahler t y r (by nlinarith) (hrd.trans hg2) (fun k => (hrc k).trans (by nlinarith))
  have hr := valuation_preserved_under_iterate_monotone hG h_alg_indep_apply (show 2 ≤ 4 by omega) norm_inv_two_real_le_one
  have homogeneous_poly_deriv_at_zero : D (aeval t r) = aeval t (derivative r) := by
    rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
  have hr' := valuation_closed_under_ring_ops_at_step_plus_two hG hL hP hD total_coeff_degree hH h_alg_indep_apply (s := 2) (by omega) norm_inv_two_real_le_one norm_inv_two_real_le_one _
    (Or.inr (Or.inr homogeneous_poly_deriv_at_zero.symm))
  have h := valuation_doubly_repeated_polynomial_expression hG hL hP hD total_coeff_degree hH h_alg_indep_apply hr hr' total_coeff_degree.1 M hM (le_refl 4) hbase
  refine valuation_preserved_under_iterate_monotone hG h_alg_indep_apply ?_ h
  have h_power_ineq_2 : M * (P.natDegree * (2 * g + 6)) ≤ g * (g * (2 * g + 6)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ total_coeff_degree.1)
  have h_sq_le_2 : (g + 2) ^ 4 ≤ (g + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have coefficients_realizable_as_mvpolynomials : 4 + g * (g * (2 * g + 6)) ≤ (g + 2) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  omega

end valuation_height_bounds_4.heights_valuations_kahler
