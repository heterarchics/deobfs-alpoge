module

public import Proofs.inverse_power_series_interp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace power_series_interpolation

section Node

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem power_series_coeff_formula_power_series_interpolation {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) {o : ℕ} {B : ℚ[X]}
    (hB : submodule_x F a color_branch_selection = (Polynomial.X - C (shifted_node F a w)) ^ o * B) :
    (∀ o' < o, PowerSeries.coeff o' (power_series_sum_definition F a w color_branch_selection) = 0) ∧
      PowerSeries.coeff o (power_series_sum_definition F a w color_branch_selection) =
        B.eval (shifted_node F a w) / (full_node_product F).eval (shifted_node F a w) ^ (2 * F.pair_relation_def) := by
  have kernel_nonzero_2 := poly_eval_nonzero F ha hu
  have h_log_height_nonneg_2 : PowerSeries.constantCoeff (shift (shifted_node F a w) (full_node_product F ^ (2 * F.pair_relation_def))) =
      (full_node_product F).eval (shifted_node F a w) ^ (2 * F.pair_relation_def) := by
    rw [shift_constant_coeff_is_eval, eval_pow]
  have q_rewrite : IsUnit (shift (shifted_node F a w) (full_node_product F ^ (2 * F.pair_relation_def))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [h_log_height_nonneg_2]; exact (pow_ne_zero _ kernel_nonzero_2).isUnit)
  have fiber_product_construction : shift (shifted_node F a w) (full_node_product F ^ (2 * F.pair_relation_def)) * power_series_sum_definition F a w color_branch_selection =
      PowerSeries.X ^ o * shift (shifted_node F a w) B := by
    rw [← action_on_supported_element F ha hu, hB, map_mul, map_pow, shift_of_linear, sub_self, map_zero, zero_add]
  obtain ⟨G, hG⟩ : PowerSeries.X ^ o ∣ power_series_sum_definition F a w color_branch_selection := q_rewrite.dvd_mul_left.1 ⟨_, fiber_product_construction⟩
  have h2 : shift (shifted_node F a w) (full_node_product F ^ (2 * F.pair_relation_def)) * G = shift (shifted_node F a w) B := by
    rw [hG, mul_left_comm] at fiber_product_construction
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) fiber_product_construction
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eq_div_iff (pow_ne_zero _ kernel_nonzero_2)]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, h_log_height_nonneg_2, shift_constant_coeff_is_eval] at h3
    rw [← h3, mul_comm]

theorem filter_card_quotient (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter (fun m => F.fin_cyclic_shift c m = F.fin_cyclic_shift c n)).card = n / k := by
  have hk : 0 < k := by have := F.two_le; omega
  have h : ∀ m, F.fin_cyclic_shift c m = F.fin_cyclic_shift c n ↔ m ≡ n [MOD k] := by
    intro m
    simp only [labeled_edge_structure.fin_cyclic_shift, Fin.ext_iff]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩
  rw [Finset.filter_congr (fun m _ => h m), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := n) hk n]
  simp

theorem eval_product_formula_power_series_interpolation {a : ℕ} (ha : (a : ℚ) ≠ 0) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) (n : ℕ) (q : ℚ[X])
    (hP : submodule_x F a color_branch_selection = (∏ m ∈ Finset.range n, F.linear_constraints a c m) * q) :
    matrix_entry_formula_power_series_interpolation F a (F.fin_cyclic_shift c n) (n / k) color_branch_selection =
      (∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
          (F.linear_constraints a c m).eval (shifted_node F a (F.fin_cyclic_shift c n))) /
        (full_node_product F).eval (shifted_node F a (F.fin_cyclic_shift c n)) ^ (2 * F.pair_relation_def) * q.eval (shifted_node F a (F.fin_cyclic_shift c n)) := by
  have heq : ∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m = F.fin_cyclic_shift c n), F.linear_constraints a c m =
      (C (a : ℚ) * (Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c n)))) ^ (n / k) := by
    rw [← filter_card_quotient F c n, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [linear_factor_eq F ha, (Finset.mem_filter.1 hm).2]
  have hB : submodule_x F a color_branch_selection = (Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c n))) ^ (n / k) *
      (C ((a : ℚ) ^ (n / k)) * (∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
        F.linear_constraints a c m) * q) := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m => F.fin_cyclic_shift c m = F.fin_cyclic_shift c n), heq, _root_.mul_pow, C_pow]
    ring
  have h1 := (power_series_coeff_formula_power_series_interpolation F ha (hu _) color_branch_selection hB).2
  rw [power_series_coefficient_equals_a_pow_times_term F ha] at h1
  apply mul_left_cancel₀ (pow_ne_zero (n / k) ha)
  rw [h1]
  simp only [eval_mul, eval_C, eval_prod]
  ring

theorem coeff_reconstruct_poly {q : ℚ[X]} {e : ℕ} (hq : q.natDegree < e) :
    interp_poly_from_vec (fun i : Fin e => q.coeff i) = q := by
  rw [interp_poly_from_vec, Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i)]
  conv_rhs => rw [q.as_sum_range' e hq]
  simp [C_mul_X_pow_eq_monomial]

end Node

end power_series_interpolation

namespace labeled_edge_structure

open power_series_interpolation

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem exists_lambda_with_magnitude {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.pair_relation_def))) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
            |((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℚ)| ^ (-((2 * F.pair_relation_def : ℕ) : ℤ)) ∧
      ∀ (f : Fin (k * (2 * F.pair_relation_def) - n) → ℚ) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ),
        (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a).mulVec color_branch_selection =
            (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def))).mulVec f →
          (∀ m : Fin (k * (2 * F.pair_relation_def)), (m : ℕ) < n → (F.matrix_row_entry a c).mulVec color_branch_selection m = 0) ∧
            (F.matrix_row_entry a c).mulVec color_branch_selection n = lam * (row_vector_from_pair (F.pair_from a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)).mulVec f () := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
      (∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
        ((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℚ)) *
      ∏ v, ((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℚ) ^ (-((2 * F.pair_relation_def : ℕ) : ℤ)), ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Finset.abs_prod, Finset.abs_prod]
    simp only [abs_zpow]
  intro f color_branch_selection hf
  have hP : submodule_x F a color_branch_selection = (∏ m ∈ Finset.range n, F.linear_constraints a c m) * interp_poly_from_vec f := by
    refine Polynomial.ext fun r => ?_
    by_cases hr : r < k * (2 * F.pair_relation_def)
    · have := congrFun hf ⟨r, hr⟩
      rwa [hermite_mulVec_coeff, mulVec_coeff_identity] at this
    · have h1 := interp_poly_nat_degree_bound F a color_branch_selection
      have h2 := interp_poly_degree_bound_power_series_interpolation (by omega : 1 ≤ k * (2 * F.pair_relation_def) - n) f
      have h3 := product_of_linear_factors_degree F ha' c n
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      exact natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [mulVec_entry_eq_formula]
    have h_frobenius_defect_eq : submodule_x F a color_branch_selection = (∏ i ∈ Finset.range (m : ℕ), F.linear_constraints a c i) *
        (F.linear_constraints a c (m : ℕ) * ((∏ i ∈ Finset.Ico ((m : ℕ) + 1) n, F.linear_constraints a c i) * interp_poly_from_vec f)) := by
      rw [hP, ← Finset.prod_range_mul_prod_Ico _ hm.le, Finset.prod_eq_prod_Ico_succ_bot hm]
      ring
    rw [eval_product_formula_power_series_interpolation F ha' hu c color_branch_selection (m : ℕ) _ h_frobenius_defect_eq]
    simp [linear_factor_eval_at_shifted_node F ha']
  · rw [mulVec_entry_eq_formula, eval_product_formula_power_series_interpolation F ha' hu c color_branch_selection n _ hP]
    have existence_special_eigenvector : F.pair_from a (F.fin_cyclic_shift c n) =
        ((((a : ℤ) * F.node (F.fin_cyclic_shift c n) + 1 : ℤ) : ℚ), (((a : ℤ) : ℤ) : ℚ)) := rfl
    have hs : ((((a : ℤ) * F.node (F.fin_cyclic_shift c n) + 1 : ℤ) : ℚ)) / (((a : ℤ) : ℤ) : ℚ) =
        shifted_node F a (F.fin_cyclic_shift c n) := by
      simp only [shifted_node]
      push_cast
      field_simp
    rw [existence_special_eigenvector, mulVec_eval_identity (by push_cast; exact ha'), hs, poly_eval_at_shifted_node F ha']
    have hU : ∏ v, ((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => Int.cast_ne_zero.2 (hu _ v)
    have hcard : ((Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n)).card = n - n / k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (n : ℕ))
        (fun m => F.fin_cyclic_shift c m = F.fin_cyclic_shift c n)
      simp only [← ne_eq] at this
      rw [filter_card_quotient, Finset.card_range] at this
      omega
    have h_jacobian_comp : ∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
        (F.linear_constraints a c m).eval (shifted_node F a (F.fin_cyclic_shift c n)) = (a : ℚ) ^ (n - n / k) *
          ∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
            ((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℚ) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by rw [linear_factor_eval_at_shifted_node F ha']; push_cast; ring
    have log_height_division_bound : ∏ v, ((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℚ) / (a : ℚ) =
        (∏ v, ((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℚ)) / (a : ℚ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn : (n : ℕ) < k * (2 * F.pair_relation_def) := n.isLt
    have h_theta_param_2 : (n : ℕ) / k ≤ n := Nat.div_le_self _ _
    have house_pow_le_pow_house : (a : ℚ) ^ (2 * (n : ℕ) + 1 - (n : ℕ) / k) =
        (a : ℚ) ^ ((n : ℕ) - (n : ℕ) / k) * ((a : ℚ) ^ k) ^ (2 * F.pair_relation_def) /
          (a : ℚ) ^ (k * (2 * F.pair_relation_def) - n - 1) := by
      rw [eq_div_iff (pow_ne_zero _ ha'), ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [h_jacobian_comp, log_height_division_bound, Finset.prod_zpow, house_pow_le_pow_house, _root_.zpow_neg, _root_.zpow_natCast, Int.cast_natCast, div_pow]
    field_simp

theorem matrix_factorization_surjectivity {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.pair_relation_def)) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ)
    (h : ∀ m : Fin (k * (2 * F.pair_relation_def)), (m : ℕ) < n → (F.matrix_row_entry a c).mulVec color_branch_selection m = 0) :
    ∃ f : Fin (k * (2 * F.pair_relation_def) - n) → ℚ, (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a).mulVec color_branch_selection =
      (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def))).mulVec f := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ n' ≤ n, ∃ q : ℚ[X], submodule_x F a color_branch_selection = (∏ m ∈ Finset.range n', F.linear_constraints a c m) * q := by
    intro n' hn'
    induction n' with
    | zero => exact ⟨submodule_x F a color_branch_selection, by simp⟩
    | succ n' ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have h0 := h ⟨n', by omega⟩ (by simp only; omega)
      rw [mulVec_entry_eq_formula, eval_product_formula_power_series_interpolation F ha' hu c color_branch_selection n' q hq] at h0
      have hμ : ∏ m ∈ (Finset.range n').filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n'),
          (F.linear_constraints a c m).eval (shifted_node F a (F.fin_cyclic_shift c n')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm => by
          rw [linear_factor_eval_at_shifted_node F ha']
          exact mul_ne_zero ha' (sub_ne_zero.2 (by exact_mod_cast F.inj.ne (Finset.mem_filter.1 hm).2.symm))
      have zero_character_bounded_denominator : q.IsRoot (shifted_node F a (F.fin_cyclic_shift c n')) := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (div_ne_zero hμ (pow_ne_zero _ (poly_eval_nonzero F ha' (hu _))))
        · exact h1
      have log_height_division_bound := mul_divByMonic_eq_iff_isRoot.2 zero_character_bounded_denominator
      refine ⟨C (a : ℚ)⁻¹ * (q /ₘ (Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c n')))), ?_⟩
      rw [Finset.prod_range_succ, hq, linear_factor_eq F ha']
      conv_lhs => rw [← log_height_division_bound]
      rw [show ∀ L d : ℚ[X], L * ((Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c n'))) * d) =
          L * (C (a : ℚ) * (Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c n')))) * (C (a : ℚ)⁻¹ * d) from fun L d => by
        rw [show L * (C (a : ℚ) * (Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c n')))) * (C (a : ℚ)⁻¹ * d) =
          L * ((Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c n'))) * d) * C ((a : ℚ) * (a : ℚ)⁻¹) by rw [C_mul]; ring,
          mul_inv_cancel₀ ha', C_1, mul_one]]
  obtain ⟨q, hq⟩ := key n le_rfl
  by_cases zero_character_bounded_denominator : q = 0
  · refine ⟨0, funext fun r => ?_⟩
    rw [hermite_mulVec_coeff, hq, zero_character_bounded_denominator, mul_zero, coeff_zero, Matrix.mulVec_zero, Pi.zero_apply]
  · have total_coeff_degree : q.natDegree < k * (2 * F.pair_relation_def) - n := by
      have h1 := interp_poly_nat_degree_bound F a color_branch_selection
      rw [hq, natDegree_mul (product_of_linear_factors_nonzero F ha' c n) zero_character_bounded_denominator, product_of_linear_factors_degree F ha' c n] at h1
      omega
    refine ⟨fun i => q.coeff i, funext fun r => ?_⟩
    rw [hermite_mulVec_coeff, mulVec_coeff_identity, coeff_reconstruct_poly total_coeff_degree, hq]

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
