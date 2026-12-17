import Proofs.langlands_chamber_conditions
import Proofs.column_update_valuation

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField bounded_height_framework_2.field_jacobian_criterion_main bounded_height_framework_2.field_jacobian_criterion_main.main_statement_part_one column_update_matrix_identities
open bounded_height_framework_2.One (lead matrix_reduction_existence_hensel_lift_main_2_2)

namespace nonarchimedean_valuation_matrix_bound
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem valuation_bound_of_kind_one_element {w : FinitePlace F} {κ : monomial_kind (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_witness_10 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (place_transition_matrix κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := column_update_matrix_inverse (Int.cast_ne_zero.2 (h_witness_10 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, column_update_matrix,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact padic_norm_of_integer_bounded w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem nonarchimedean_matrix_factorization_bound (matrix_reduction : matrix_reduction_existence_hensel_lift_main_2_2) (h_irreducible_decomp : irreducible_decomposition) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((cross_file_main_result M (choose_ordering w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((cross_file_main_result M (choose_ordering w M)).2 i k) ≤ 1 := by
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
  obtain ⟨branch_shift_constraint, finrank_eq_3, -, huw, exp_nilpotent_intertiner, house_one_le_one_house_function_and_theta_polynomials⟩ := hfin w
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
    simp only [data_bundle_witt_vector_valuation_filtration_3.reduction_matrix, finrank_eq_3, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (ceil_t_pow : ℕ) < pair_element ∧ (ceil_t_pow : ℕ) < s
    · simpa [Matrix.mul_apply, data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, hk] using (hMin.2.2.1 l ⟨ceil_t_pow, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, data_bundle_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, hk] using hΦ l (ch.π pair_element ceil_t_pow)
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
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3] using huw
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3] using (exp_nilpotent_intertiner l).1
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (exp_nilpotent_intertiner l).2 using 2
    by_cases transfer_prop_a : (d.κ₁ w).kind = 2 <;>
      simp only [transfer_prop_a, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_u0_le_u, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, h_degree_cond, finrank_eq_3, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_filter_cond.1 _ _ | simp
  · simp [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type, data_bundle_witt_vector_valuation_filtration_3.inverse_flag, h_degree_cond, finrank_eq_3]
  · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.eval_variable_type] using h_filter_cond.2 q.1 q.2

end bounded_height_framework_2.witt_vector_valuation_filtration
