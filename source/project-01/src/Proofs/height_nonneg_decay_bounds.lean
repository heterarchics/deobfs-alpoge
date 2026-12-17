import Proofs.growth_hierarchy_implications

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (lead matrix_reduction_existence_hensel_lift_main_2_2)
open diophantine_approximation_height_bounds (ht)

namespace imp_prop_a
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem ht_nonneg_height_degree_bounds_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_bound {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ conductor_sum c := by
  unfold conductor_sum
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c j)]

omit [NumberField F] in
theorem house_degree_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski K := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem field_quantity_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ height_bound_constant_def K := by
  unfold height_bound_constant_def
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), house_degree_nonneg K]

theorem pos_zero_two_g (f_is_additive : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) {g : ℕ} (hg : 0 < g) : 0 < step_three 0 2 g :=
  hg.trans_le (((f_is_additive 0).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (f_is_additive 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)

theorem one_le_d (d : data_bundle_witt_vector_valuation_filtration_3 F s r) : 1 ≤ d.loc_scale :=
  Nat.ceil_pos.2 (Real.exp_pos _)

theorem pos_given_positive_fields (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (left_kernel_of_one_minus_eps : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.log_threshold := by
  unfold data_bundle_witt_vector_valuation_filtration_3.log_threshold data_bundle_witt_vector_valuation_filtration_3.loc_scale
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2

theorem exp_log_decay_bound {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)

theorem ceil_div_mul_ge {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)

theorem bound_on_number_field_height_bounds_4 {φ : Type} (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.log_threshold) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : monomial_kind (Fin s ⊕ Fin r)} (from_membership : κ.kind ≠ 1) (finrank_eq_3 : κ.real = true) (pair_element : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.reduction_matrix ch κ pair_element l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [data_bundle_witt_vector_valuation_filtration_3.reduction_matrix, place_transition_matrix]
  simp only [from_membership, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, finrank_eq_3, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : (0 : ℝ) < d.loc_scale := by exact_mod_cast one_le_d d
  by_cases hk : (k : ℕ) < pair_element ∧ (k : ℕ) < s
  · refine exp_log_decay_bound (A := max (d.L ⟨k, hk.2⟩) 0) ?_ aeval_homogeneous_scalar_mul_polynomial_kernel_quotient ?_
    · simp only [data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [data_bundle_witt_vector_valuation_filtration_3.size, hk, and_self, ↓reduceDIte]
      exact ceil_div_mul_ge hℓ
  · refine exp_log_decay_bound (A := 0) ?_ aeval_homogeneous_scalar_mul_polynomial_kernel_quotient ?_
    · simp only [data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [data_bundle_witt_vector_valuation_filtration_3.size, hk, ↓reduceDIte, zero_add]
      exact ceil_div_mul_ge hℓ

omit [NumberField F] in
theorem nonarchimedean_matrix_factorization_bound (matrix_reduction : matrix_reduction_existence_hensel_lift_main_2_2) (h_irreducible_decomp : irreducible_decomposition) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((cross_file_main_result M (choose_ordering w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((cross_file_main_result M (choose_ordering w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold cross_file_main_result
  split_ifs with h
  · set τ := choose_ordering w M
    obtain ⟨Y, B, h_y_b⟩ := h_irreducible_decomp F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => bounded_lu_decomposition M τ p.1 p.2) ⟨(Y, B), h_y_b⟩
    have hτ : ∀ i l, w (One.det_update_col_def M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := matrix_reduction F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.det_update_col_def M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end imp_prop_a
open imp_prop_a

theorem matrix_factorization_existence_witt_vector_valuation_filtration_3_2 : imp_prop_a := by
  intro f_is_additive matrix_reduction h_irreducible_decomp F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, h_d_in_adjoin, -, hKW, -, -, h_first_3, -, -, left_kernel_of_one_minus_eps, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨branch_shift_constraint, finrank_eq_3, h_index_eq, huw, exp_nilpotent_intertiner⟩ := hinf w
  have h_u0_le_u := (hu true).1
  obtain ⟨h_degree_cond, horder⟩ := hC.2.1 (d.infinite_place_coefficient_data w) branch_shift_constraint
    fun j => choose_ordering w.1 (d.reduction_matrix ch (d.infinite_place_coefficient_data w) j)
  replace h_degree_cond : ch.shape (d.classify_infinite_place ch w) = d.infinite_place_coefficient_data w := h_degree_cond
  replace horder : ch.order (d.classify_infinite_place ch w) =
      fun j : Fin (s + 1) => choose_ordering w.1 (d.reduction_matrix ch (d.infinite_place_coefficient_data w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans h_first_3)
  have h_pos_zero_two : (1 : ℝ) ≤ step_three 0 2 g := by exact_mod_cast pos_zero_two_g f_is_additive hg
  have h_pos_2 : 0 < d.J := by
    have h1 := one_le_height_bound c
    have h2 := field_quantity_nonneg F
    nlinarith
  have hℓ := pos_given_positive_fields d h_pos_2 (by omega) (by omega)
  have from_membership : (d.infinite_place_coefficient_data w).kind ≠ 1 := by rw [h_index_eq]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [data_bundle_witt_vector_valuation_filtration_3.step_decomposition_threshold_weight_reduction_data, h_degree_cond, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact nonarchimedean_matrix_factorization_bound matrix_reduction h_irreducible_decomp
      (bound_on_number_field_height_bounds_4 d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) from_membership finrank_eq_3 j₀)
  have h_filter_cond := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3] using huw
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3] using (exp_nilpotent_intertiner l).1
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3, h_index_eq, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (exp_nilpotent_intertiner l).2 using 2
    simp only [pow_one, zpow_add₀ h_u0_le_u, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, h_degree_cond, finrank_eq_3,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_d d)
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type] using h_filter_cond.2 q.1 q.2

end bounded_height_framework_2.witt_vector_valuation_filtration
