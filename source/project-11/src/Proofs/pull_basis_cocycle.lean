module

public import Proofs.cocycle_rotation_number
public import Proofs.ceil_div_offset

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K)

theorem pull_basis_degree_sum (e : ℕ) : log_cubed_bound ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, log_cubed_bound (𝔟.b (edge_length Λ.q r e)) := pull_weight_sum_cocycle_rotation_degree_bounds_2 Λ.q_pos 𝔟.b e

theorem pull_basis_consecutive_difference (e : ℕ) :
    log_cubed_bound ((𝔟.pull Λ).b (e + 1)) - log_cubed_bound ((𝔟.pull Λ).b e) = log_cubed_bound (𝔟.b (e / Λ.q + 1)) - log_cubed_bound (𝔟.b (e / Λ.q)) := by
  rw [pull_basis_degree_sum, pull_basis_degree_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (ceil_div_offset_succ_case Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(ceil_div_offset_succ_case Λ.q_pos r e).2 hr, sub_self]

theorem pull_preserves_cocycle_rotation_degree_bounds_2 : (𝔟.pull Λ).rank_in_subset = 𝔟.rank_in_subset := by
  simp only [integral_element_structure.rank_in_subset, pull_basis_consecutive_difference]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => log_cubed_bound (𝔟.b (m + 1)) - log_cubed_bound (𝔟.b m)

theorem pull_scaled_identity (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).rank_in_subset - log_cubed_bound ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.rank_in_subset - log_cubed_bound (𝔟.b m)) := by
  rw [pull_preserves_cocycle_rotation_degree_bounds_2, pull_basis_degree_sum, Finset.sum_congr rfl fun r _ => by rw [ceil_div_offset_exact_multiple r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem pull_preserves_cocycle_rotation_degree_bounds_3 : (𝔟.pull Λ).bdd_above_condition ↔ 𝔟.bdd_above_condition := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← pull_scaled_identity]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).linear_minus_valuation_monotone (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (pull_scaled_identity 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem pull_scales : (𝔟.pull Λ).sup_value = Λ.q * 𝔟.sup_value := by
  by_cases h : 𝔟.bdd_above_condition
  · have h' := ((pull_preserves_cocycle_rotation_degree_bounds_3 𝔟 Λ).2 h).density_is_limit.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (pull_scaled_identity 𝔟 Λ)) (h.density_is_limit.const_mul _)
  · rw [integral_element_structure.sup_value, integral_element_structure.sup_value, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pull_preserves_cocycle_rotation_degree_bounds_3 𝔟 Λ).1 h), mul_zero]

theorem submatrix_pullback (p : K × K) (e : ℕ) (r : Fin Λ.q) : (pair_to_monomial_matrix p e).submatrix id (top_index e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (edge_length Λ.q r e - 1))) • pair_to_monomial_matrix (Λ.φ p.1, Λ.φ p.2) (edge_length Λ.q r e) := by
  ext _ j
  have h := (ceil_div_offset_iff r.2).1 (show edge_length Λ.q r e - 1 < edge_length Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, edge_length Λ.q r e - 1 = j + d := ⟨edge_length Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, pair_to_monomial_matrix, top_index, Matrix.smul_apply, Λ.phi_factorization, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem pull_map_point {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).support_pair p = 𝔟.support_pair (Λ.φ p.1, Λ.φ p.2) := by
  refine submodule_antisymm_via_rank (iSup_le fun e => ?_) ?_
  · refine (congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.map _) (pull_equals_approx 𝔟.b e)).trans_le
      (sup_map_le_of_submatrix_map_le (arith_progression_bijection Λ.q_pos e) fun r => ?_)
    rw [submatrix_pullback]
    exact (sub_map_smul_le_submodule_lattice_operations_3 _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (pair_to_monomial_matrix (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [integral_element_structure.pointwise_equals_global_limit _ hp, integral_element_structure.pointwise_equals_global_limit _ (phi_preserves_nonzero Λ hp), pull_preserves_cocycle_rotation_degree_bounds_2]

theorem power_equals_expand (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : matrix_row_to_poly g i ^ Λ.q = expand K Λ.q (matrix_row_to_poly (g.map Λ.φ) i) :=
  linear_binomial_expand Λ (g i 0) (g i 1)

theorem trunc_submatrix_identity (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * matrix_to_companion_matrix g (Λ.q * m)).submatrix (top_index n r') (top_index _ r) =
      (matrix_row_to_poly g 0 ^ (r : ℕ) * matrix_row_to_poly g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (edge_length Λ.q r' n) (edge_length Λ.q r (Λ.q * m)) * matrix_to_companion_matrix (g.map Λ.φ) (edge_length Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [trunc_commutes_with_v, trunc_commutes_with_v]
  refine expand_submatrix_scalar (f := fun j => matrix_row_to_poly g 0 ^ (top_index _ r j : ℕ) * matrix_row_to_poly g 1 ^ (Λ.q * m - 1 - top_index _ r j))
    (matrix_entry_product_natDegree_lt g r) (fun j => ?_) n r'
  have hm := ceil_div_offset_exact_multiple r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : edge_length Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [top_index, h₁, h₂, map_mul, _root_.map_pow, ← power_equals_expand, ← pow_mul, pow_add]
  ring

theorem pull_lattice_eq_scaled_pull {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).truncation_submodule g n = good_tuple_structure_truncated_gauge_approximation.pull Λ.q (𝔟.truncation_submodule (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine submodule_antisymm_via_rank (iSup_le fun e => ?_) ?_
  · refine (truncation_map_monotone (adjoin_subalgebra _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.map _) (preimage_under_inverse_cocycle hg _)).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map _ _ _)).trans_le ?_
    refine pull_map_bound_by_residue_bounds Λ.q_pos fun r' r => ?_
    rw [trunc_submatrix_identity, ← Matrix.inv_eq_left_inv hinv]
    refine (sub_map_smul_le_submodule_lattice_operations_3 _ _ _).trans ?_
    rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← preimage_under_inverse_cocycle hg']
    exact le_iSup (fun e => ((𝔟.b e).reindex_T (matrix_to_companion_matrix (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [pull_weight_sum_cocycle_rotation_degree_bounds_2 Λ.q_pos, basis_map_formula _ hg, basis_map_formula _ hg', pull_preserves_cocycle_rotation_degree_bounds_2, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_ceil_div_offset_eq Λ.q_pos, le_refl]

theorem up_frobenius (s : OnePoint K) : one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s) = (one_point_to_matrix_matrix_step_filtration_foundations s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [one_point_to_matrix_matrix_step_filtration_foundations, chain_threshold_structure.up]

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
