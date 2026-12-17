module
public import Proofs.cocycle_truncation
public import Proofs.arithmetic_progression_partition

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K)

theorem pull_decompose (e : ℕ) : theta_log_map ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, theta_log_map (𝔟.b (level_bound Λ.q r e)) :=
  pull_weight_sum_cocycle_rotation_degree_bounds_3 Λ.q_pos 𝔟.b e

theorem pull_b_step_difference_identity (e : ℕ) :
    theta_log_map ((𝔟.pull Λ).b (e + 1)) - theta_log_map ((𝔟.pull Λ).b e) = theta_log_map (𝔟.b (e / Λ.q + 1)) - theta_log_map (𝔟.b (e / Λ.q)) := by
  rw [pull_decompose, pull_decompose, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (count_step_behavior Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(count_step_behavior Λ.q_pos r e).2 hr, sub_self]

theorem pull_preserves_cocycle_rotation_degree_bounds_4 : (𝔟.pull Λ).rank_in_subset = 𝔟.rank_in_subset := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold integral_element_structure.rank_in_subset
  simp only [pull_b_step_difference_identity]
  exact hs.iSup_comp fun m => theta_log_map (𝔟.b (m + 1)) - theta_log_map (𝔟.b m)

theorem pull_scaled_index_identity (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).rank_in_subset - theta_log_map ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.rank_in_subset - theta_log_map (𝔟.b m)) := by
  rw [pull_preserves_cocycle_rotation_degree_bounds_4, pull_decompose, Finset.sum_congr rfl fun r _ => by rw [product_inequalities r.2 m]]
  simp
  ring

theorem pull_preserves_cocycle_rotation_degree_bounds_5 : (𝔟.pull Λ).bdd_above_condition ↔ 𝔟.bdd_above_condition := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / Λ.q, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [le_div_iff₀ hq, mul_comm, ← pull_scaled_index_identity]
    exact hC ⟨_, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨Λ.q * C, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact ((𝔟.pull Λ).monotone_e_step_size_minus_norm_b (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (pull_scaled_index_identity 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

theorem pull_scales_by_q : (𝔟.pull Λ).digit_weighted_with_piecewise_gamma = Λ.q * 𝔟.digit_weighted_with_piecewise_gamma := by
  by_cases h : 𝔟.bdd_above_condition
  · exact tendsto_nhds_unique ((((pull_preserves_cocycle_rotation_degree_bounds_5 𝔟 Λ).2 h).limit_converges_to_c.comp
      (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)).congr (pull_scaled_index_identity 𝔟 Λ))
      (h.limit_converges_to_c.const_mul _)
  · unfold integral_element_structure.digit_weighted_with_piecewise_gamma
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pull_preserves_cocycle_rotation_degree_bounds_5 𝔟 Λ).1 h), mul_zero]

theorem submatrix_decomposition (p : K × K) (e : ℕ) (r : Fin Λ.q) : (row_vector_from_pair p e).submatrix id (property_R_monotone_with_params e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (level_bound Λ.q r e - 1))) • row_vector_from_pair (Λ.φ p.1, Λ.φ p.2) (level_bound Λ.q r e) := by
  ext u j
  have hj : (j : ℕ) < level_bound Λ.q r e := j.2
  have hlast : Λ.q * (level_bound Λ.q r e - 1) + r < e := (count_below_iff_lt r.2).1 (by omega)
  have hmul : Λ.q * (j : ℕ) ≤ Λ.q * (level_bound Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : e - 1 - (Λ.q * (j : ℕ) + r) = (e - 1 - r - Λ.q * (level_bound Λ.q r e - 1)) + Λ.q * (level_bound Λ.q r e - 1 - j) := by
    rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]
    omega
  simp only [Matrix.submatrix_apply, row_vector_from_pair, property_R_monotone_with_params, Matrix.smul_apply, smul_eq_mul, Λ.germ_limit_hom_eq_iff_eventually]
  rw [e₂, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem pull_map_point {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).box_sum_over_finite_set p = 𝔟.box_sum_over_finite_set (Λ.φ p.1, Λ.φ p.2) := by
  refine eq_of_le_and_rank_le_cocycle_rotation_degree_bounds ?_ (le_of_eq (by rw [integral_element_structure.norm_of_eq_step_size _ hp, integral_element_structure.norm_of_eq_step_size _ (phi_preserves_nonzero Λ hp), pull_preserves_cocycle_rotation_degree_bounds_4]))
  refine iSup_le fun e => ?_
  rw [show (𝔟.pull Λ).b e = _ from pull_equals_approx 𝔟.b e]
  refine lift_map_le_of_submatrix_bound (pairing_bijection_sigma Λ.q_pos e) fun r => ?_
  rw [submatrix_decomposition]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans (le_iSup_of_le _ le_rfl)

theorem charpoly_entry_qth_power_expansion (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : matrix_row_to_poly g i ^ Λ.q = expand K Λ.q (matrix_row_to_poly (g.map Λ.φ) i) := by
  simpa [matrix_row_to_poly] using frobenius_twist_linear_polynomial Λ _ _

theorem trunc_submatrix_coefficient (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * left_J_negation g (Λ.q * m)).submatrix (property_R_monotone_with_params n r') (property_R_monotone_with_params _ r) =
      (matrix_row_to_poly g 0 ^ (r : ℕ) * matrix_row_to_poly g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (level_bound Λ.q r' n) (level_bound Λ.q r (Λ.q * m)) * left_J_negation (g.map Λ.φ) (level_bound Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : level_bound Λ.q r (Λ.q * m) = m := product_inequalities r.2 m
  have total_coeff_degree : (matrix_row_to_poly g 0 ^ (r : ℕ) * matrix_row_to_poly g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (one_point_poly_degree_le_one ..))
      (natDegree_pow_le_of_le _ (one_point_poly_degree_le_one ..))).trans_lt ?_
    have := r.2
    omega
  have hf : ∀ j : Fin (level_bound Λ.q r (Λ.q * m)),
      matrix_row_to_poly g 0 ^ (Λ.q * (j : ℕ) + r) * matrix_row_to_poly g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (matrix_row_to_poly g 0 ^ (r : ℕ) * matrix_row_to_poly g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (matrix_row_to_poly (g.map Λ.φ) 0 ^ (j : ℕ) * matrix_row_to_poly (g.map Λ.φ) 1 ^ (level_bound Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have e₁ : Λ.q * m - 1 - (Λ.q * j + r) = (Λ.q - 1 - r) + Λ.q * k := by omega
    have e₂ : level_bound Λ.q r (Λ.q * m) - 1 - j = k := by omega
    simp only [_root_.map_mul, _root_.map_pow, ← charpoly_entry_qth_power_expansion]
    rw [e₁, e₂, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [trunc_commutes, trunc_commutes]
  exact submatrix_expand_scalar total_coeff_degree hf n r'

theorem pull_factors_through {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).cons_vector g n = compatible_family_truncated_gauge_approximation.pull Λ.q (𝔟.cons_vector (g.map Λ.φ)) n := by
  have h_g_property_2 : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine eq_of_le_and_rank_le_cocycle_rotation_degree_bounds ?_ (le_of_eq ?_)
  · rw [pull_equals_approx]
    refine iSup_le fun e => ?_
    refine le_trans (truncation_monotone_cocycle_rotation_degree_bounds (p_adic_lift_bound (𝔟.pull Λ) hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)) ?_
    change (((𝔟.pull Λ).b (Λ.q * e)).preimage_2 (left_J_negation g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
    rw [preimage_map_transition_inv hg, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, show (𝔟.pull Λ).b (Λ.q * e) = _ from pull_equals_approx 𝔟.b _]
    refine lift_map_le_of_submatrix_bound (pairing_bijection_sigma Λ.q_pos _) fun r => ?_
    refine map_lift_le_of_submatrix_bound (property_R_monotone_with_params n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, trunc_submatrix_coefficient]
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans (le_iSup_of_le (level_bound Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [preimage_map_transition_inv h_g_property_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hinv]
  · rw [pull_weight_sum_cocycle_rotation_degree_bounds_3 Λ.q_pos, degree_of_group_action _ hg, pull_preserves_cocycle_rotation_degree_bounds_4]
    simp only [degree_of_group_action 𝔟 h_g_property_2, ← Finset.sum_mul, ← Nat.cast_sum, sum_counts_equals_e Λ.q_pos]

theorem norm_up_pow_mul (s : OnePoint K) : one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s) = (one_point_matrix_matrix_step_filtration_foundations s).map Λ.φ := by
  induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [one_point_matrix_matrix_step_filtration_foundations, chain_threshold_structure.up]

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
