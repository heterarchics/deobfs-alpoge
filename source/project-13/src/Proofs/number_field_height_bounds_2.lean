import Proofs.chamber_height_bounds
import Proofs.tower_growth_iterate_bounds

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (lead hermite_bound_exists)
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
theorem field_quantity_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ height_offset K := by
  unfold height_offset
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), house_degree_nonneg K]

theorem pos_zero_two_g (f_is_additive : good_function_property_number_field_approximation_and_witt_vectors) {g : ℕ} (hg : 0 < g) : 0 < step_three 0 2 g :=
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
    {κ : monomial_kind (Fin s ⊕ Fin r)} (from_membership : κ.kind ≠ 1) (finrank_eq_2 : κ.real = true) (pair_element : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.reduction_matrix ch κ pair_element l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [data_bundle_witt_vector_valuation_filtration_3.reduction_matrix, place_transition_matrix]
  simp only [from_membership, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, finrank_eq_2, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (0 : ℝ) < d.loc_scale := by exact_mod_cast one_le_d d
  by_cases hk : (k : ℕ) < pair_element ∧ (k : ℕ) < s
  · refine exp_log_decay_bound (A := max (d.L ⟨k, hk.2⟩) 0) ?_ eval2_homogeneous_scaling_compatible_embedding_lifting ?_
    · simp only [data_bundle_witt_vector_valuation_filtration_3.param_matrix, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [data_bundle_witt_vector_valuation_filtration_3.size, hk, and_self, ↓reduceDIte]
      exact ceil_div_mul_ge hℓ
  · refine exp_log_decay_bound (A := 0) ?_ eval2_homogeneous_scaling_compatible_embedding_lifting ?_
    · simp only [data_bundle_witt_vector_valuation_filtration_3.param_matrix, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [data_bundle_witt_vector_valuation_filtration_3.size, hk, ↓reduceDIte, zero_add]
      exact ceil_div_mul_ge hℓ

omit [NumberField F] in
theorem nonarchimedean_matrix_factorization_bound (matrix_reduction : hermite_bound_exists) (h_irreducible_decomp : irreducible_decomposition) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((choose_lu_decomposition M (choose_ordering w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((choose_lu_decomposition M (choose_ordering w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold choose_lu_decomposition
  split_ifs with h
  · set τ := choose_ordering w M
    obtain ⟨Y, B, h_y_b⟩ := h_irreducible_decomp F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => bounded_lu_decomposition M τ p.1 p.2) ⟨(Y, B), h_y_b⟩
    have hτ : ∀ i l, w (One.next_lead_determinant M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := matrix_reduction F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.next_lead_determinant M τ i l) ≤ w (lead M τ i.succ))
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
  obtain ⟨-, hs, -, hsK, h_d_in_adjoin, -, hKW, -, -, h_first, -, -, left_kernel_of_one_minus_eps, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨branch_shift_constraint, finrank_eq_2, h_index_eq, huw, exp_nilpotent_intertiner⟩ := hinf w
  have h_u0_le_u := (hu true).1
  obtain ⟨h_degree_cond, horder⟩ := hC.2.1 (d.infinite_place_coefficient_data w) branch_shift_constraint
    fun j => choose_ordering w.1 (d.reduction_matrix ch (d.infinite_place_coefficient_data w) j)
  replace h_degree_cond : ch.shape (d.classify_infinite_place ch w) = d.infinite_place_coefficient_data w := h_degree_cond
  replace horder : ch.order (d.classify_infinite_place ch w) =
      fun j : Fin (s + 1) => choose_ordering w.1 (d.reduction_matrix ch (d.infinite_place_coefficient_data w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans h_first)
  have h_pos_zero_two : (1 : ℝ) ≤ step_three 0 2 g := by exact_mod_cast pos_zero_two_g f_is_additive hg
  have h_pos : 0 < d.J := by
    have h1 := one_le_height_bound c
    have h2 := field_quantity_nonneg F
    nlinarith
  have hℓ := pos_given_positive_fields d h_pos (by omega) (by omega)
  have from_membership : (d.infinite_place_coefficient_data w).kind ≠ 1 := by rw [h_index_eq]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [data_bundle_witt_vector_valuation_filtration_3.step_decomposition_threshold_weight_reduction_data, h_degree_cond, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact nonarchimedean_matrix_factorization_bound matrix_reduction h_irreducible_decomp
      (bound_on_number_field_height_bounds_4 d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) from_membership finrank_eq_2 j₀)
  have h_filter_cond := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2] using huw
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2] using (exp_nilpotent_intertiner l).1
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2, h_index_eq, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (exp_nilpotent_intertiner l).2 using 2
    simp only [pow_one, zpow_add₀ h_u0_le_u, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, h_degree_cond, finrank_eq_2,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_d d)
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way] using h_filter_cond.2 q.1 q.2

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField bounded_height_framework.field_jacobian_criterion_main bounded_height_framework.field_jacobian_criterion_main.finite_place_product_formula column_update_matrix_identities
open bounded_height_framework.One (lead hermite_bound_exists)

namespace nonarchimedean_valuation_matrix_bound
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem valuation_bound_of_kind_one_element {w : FinitePlace F} {κ : monomial_kind (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_witness_3 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (place_transition_matrix κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := column_update_matrix_inverse (Int.cast_ne_zero.2 (h_witness_3 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, column_update_matrix,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact finite_place_rational_bounded w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem nonarchimedean_matrix_factorization_bound (matrix_reduction : hermite_bound_exists) (h_irreducible_decomp : irreducible_decomposition) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((choose_lu_decomposition M (choose_ordering w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((choose_lu_decomposition M (choose_ordering w M)).2 i k) ≤ 1 := by
  unfold choose_lu_decomposition
  split_ifs with h
  · set τ := choose_ordering w M
    obtain ⟨Y, B, h_y_b⟩ := h_irreducible_decomp F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => bounded_lu_decomposition M τ p.1 p.2) ⟨(Y, B), h_y_b⟩
    have hτ : ∀ i l, w (One.next_lead_determinant M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := matrix_reduction F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.next_lead_determinant M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end nonarchimedean_valuation_matrix_bound
open nonarchimedean_valuation_matrix_bound

theorem finite_place_bound_instance : nonarchimedean_valuation_matrix_bound := by
  intro matrix_reduction h_irreducible_decomp F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨branch_shift_constraint, finrank_eq_2, -, huw, exp_nilpotent_intertiner, house_one_le_one_house_function_and_theta_polynomials⟩ := hfin w
  have h_u0_le_u := (hu false).1
  obtain ⟨h_degree_cond, horder⟩ := hC.2.1 (d.κ₁ w) branch_shift_constraint
    fun j => choose_ordering w.1 (d.reduction_matrix ch (d.κ₁ w) j)
  replace h_degree_cond : ch.shape (d.classify_finite_place ch w) = d.κ₁ w := h_degree_cond
  replace horder : ch.order (d.classify_finite_place ch w) =
      fun j : Fin (s + 1) => choose_ordering w.1 (d.reduction_matrix ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (place_transition_matrix (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    valuation_bound_of_kind_one_element h_u0_le_u huw branch_shift_constraint.2.2 fun h => (house_one_le_one_house_function_and_theta_polynomials h).2
  have hM : ∀ (pair_element : ℕ) l ceil_t_pow, w (d.reduction_matrix ch (d.κ₁ w) pair_element l ceil_t_pow) ≤ 1 := by
    intro pair_element l ceil_t_pow
    simp only [data_bundle_witt_vector_valuation_filtration_3.reduction_matrix, finrank_eq_2, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (ceil_t_pow : ℕ) < pair_element ∧ (ceil_t_pow : ℕ) < s
    · simpa [Matrix.mul_apply, data_bundle_witt_vector_valuation_filtration_3.param_matrix, hk] using (hMin.2.2.1 l ⟨ceil_t_pow, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, data_bundle_witt_vector_valuation_filtration_3.param_matrix, hk] using hΦ l (ch.π pair_element ceil_t_pow)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [data_bundle_witt_vector_valuation_filtration_3.step_decomposition_threshold_weight_reduction_data, h_degree_cond, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact nonarchimedean_matrix_factorization_bound matrix_reduction h_irreducible_decomp (fun x y => w.add_le x y) (hM j₀)
  have h_filter_cond := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2] using huw
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2] using (exp_nilpotent_intertiner l).1
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (exp_nilpotent_intertiner l).2 using 2
    by_cases transfer_prop_a : (d.κ₁ w).kind = 2 <;>
      simp only [transfer_prop_a, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_u0_le_u, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, h_degree_cond, finrank_eq_2, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, h_degree_cond, finrank_eq_2]
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way] using h_filter_cond.2 q.1 q.2

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

namespace degree_bound_from_heights
variable {F : Type} [Field F]

theorem diagonal_entry_nonzero_matrix_log_division_identities (hD : irreducible_decomposition) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (choose_lu_decomposition M τ).2 i i ≠ 0 := by
  unfold choose_lu_decomposition
  split_ifs with h
  · obtain ⟨Y, B, h_y_b⟩ := hD F ι n M τ h
    have hF : bounded_lu_decomposition M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => bounded_lu_decomposition M τ p.1 p.2)
      ⟨(Y, B), h_y_b⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_of_product_quotient (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (boolean_component_weight : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos boolean_component_weight).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem sum_linear_combination {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_zero_outside_support [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem div_ineq_from_mul {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem mul_distribute_over_quotients {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end degree_bound_from_heights

open degree_bound_from_heights in
theorem main_result_8 : degree_bound_from_heights := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_6, -, h_approx_bound_12, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, degree_bound_eq⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_extra_6.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i ≠ 0 := fun f i =>
    diagonal_entry_nonzero_matrix_log_division_identities hD _ _ i
  have h_poly_eval : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have homogeneous_scaling_identity : (0 : ℕ) < d.loc_scale := Nat.ceil_pos.2 (Real.exp_pos _)
  have boolean_component_weight : ∀ a, d.inverse_flag a ≠ 0 := by
    intro a
    cases a
    · simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag]
    · simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, homogeneous_scaling_identity.ne']
  have nonvanishing_log_representation : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.sum_elim_three_way ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.recursive_weight j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) -
        ((ch.shape f).monomial_kind_degree d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.column_weight j * Real.log (w (d.inverse_flag (ch.shape f).real))) := by
    intro w f
    have h1 := log_of_product_quotient w hX (h_poly_eval f) (hu (ch.shape f).real).1 (boolean_component_weight (ch.shape f).real) d.D
      (d.T - 2 * d.recursive_weight j - 1) ((ch.shape f).monomial_kind_degree d.D d.W) (d.column_weight j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_shape_classify : ∀ v, ch.shape (d.classify_infinite_place ch v) = d.infinite_place_coefficient_data v := fun v =>
    (hC.2.1 (d.infinite_place_coefficient_data v) (hinf v).1 _).1
  have classify_finite_shape : ∀ w, ch.shape (d.classify_finite_place ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_infinite_place_prop : ∀ v : InfinitePlace F,
      Real.log (v ((d.sum_elim_three_way ch e).β (some j) (d.classify_infinite_place ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.recursive_weight j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch v) j).2 i i)) -
          ((d.infinite_place_coefficient_data v).monomial_kind_degree d.D d.W * Real.log (v (d.u true)) + d.column_weight j * -d.log_threshold) := by
    intro v
    have h1 := nonvanishing_log_representation v.1 (d.classify_infinite_place ch v)
    have h2 : v.1 (d.inverse_flag true) = ((d.loc_scale : ℕ) : ℝ)⁻¹ := by
      simp only [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.loc_scale)
    rw [h_shape_classify v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_forall_finite_place : ∀ w : FinitePlace F,
      Real.log (w ((d.sum_elim_three_way ch e).β (some j) (d.classify_finite_place ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.recursive_weight j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) -
          (d.κ₁ w).monomial_kind_degree d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := nonvanishing_log_representation w.1 (d.classify_finite_place ch w)
    have h2 : w.1 (d.inverse_flag false) = 1 := by simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag]
    rw [classify_finite_shape w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_last_mul_zero : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_last_mul_zero.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have mul_support_subset : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_last_mul_zero.mem_toFinset.2 hw)))
  have h_t_upper : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_degree_zero : ∀ w ∉ S, (((d.κ₁ w).monomial_kind_degree d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [monomial_kind.monomial_kind_degree, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_zero_outside_support (h_t_upper _ i) hw
  have sum_finite_places : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.sum_elim_three_way ch e).β (some j) (d.classify_finite_place ch w))) =
      ∑ w ∈ T, Real.log (w ((d.sum_elim_three_way ch e).β (some j) (d.classify_finite_place ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_w_mem_t => hw ?_
    beta_reduce
    rw [h_forall_finite_place w, log_zero_outside_support mul_support_subset h_w_mem_t, hGf w h_w_mem_t,
      h_degree_zero w fun h => h_w_mem_t (hST h)]
    ring
  have finite_sum_bound : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_w_mem_t => hw (hGf w h_w_mem_t)
  have positivity_and_upper_bound := sum_linear_combination Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.sum_elim_three_way ch e).β (some j) (d.classify_infinite_place ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.infinite_place_coefficient_data v).monomial_kind_degree d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.recursive_weight j - 1 : ℕ) : ℝ) (d.column_weight j * d.log_threshold)
    (fun v _ => by rw [h_infinite_place_prop v]; ring)
  have E2 := sum_linear_combination T
    (fun w : FinitePlace F => Real.log (w ((d.sum_elim_three_way ch e).β (some j) (d.classify_finite_place ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).monomial_kind_degree d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.recursive_weight j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_forall_finite_place w]; ring)
  have scaled_lift_zmod : ∑ w ∈ T, ((d.κ₁ w).monomial_kind_degree d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).monomial_kind_degree d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ w_in_s => by rw [h_degree_zero w w_in_s, zero_mul]).symm
  have lie_adjugation_intertwining : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ mul_support_subset, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have weight_decomposition_proximity : d.power_param ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_infinite_place ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.step_decomposition_threshold_weight_reduction_data ch (d.classify_finite_place ch w) j).2 i i))) := by
    rw [data_bundle_witt_vector_valuation_filtration_3.power_param, finite_sum_bound]
  have valuation_integrality_spectral : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have r_nonneg : 0 ≤ archimedean_log_sum d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : archimedean_log_sum d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : archimedean_log_sum d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.infinite_place_coefficient_data d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_approx_bound_12 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have cl_plus_aj_bound := div_ineq_from_mul hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_mem_5 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (archimedean_log_sum d S / finrank ℚ F)
    (d.power_param ch j / finrank ℚ F) r_nonneg hR1 (by linarith [cl_plus_aj_bound])
  have mul_le_mul_2 := mul_le_mul_of_nonneg_left h_mem_5 hd.le
  rw [mul_distribute_over_quotients hd.ne'] at mul_le_mul_2
  have valuation_descend := congrArg (fun z : ℝ => (d.D : ℝ) * z) lie_adjugation_intertwining
  have ideal_power_membership_2 := congrArg (fun z : ℝ => ((d.T - 2 * d.recursive_weight j - 1 : ℕ) : ℝ) * z) weight_decomposition_proximity
  simp only [mul_add, mul_zero, mul_neg] at valuation_descend ideal_power_membership_2
  rw [log_absolute_value_diophantine_approximation_framework_2, sum_finite_places, positivity_and_upper_bound, E2, scaled_lift_zmod, valuation_integrality_spectral]
  unfold archimedean_log_sum at mul_le_mul_2
  linarith

end bounded_height_framework.witt_vector_valuation_filtration

end
