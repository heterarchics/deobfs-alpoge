module

public import Proofs.step_function_degree_bounds
public import Proofs.height_sublattice_bounds
import Proofs.empty_module_7

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem int_matrix_map_from_cols : matrix_map_int_to_ring ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (matrix_map_int_to_ring ℚ r) 1 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem rational_map_preserves_identity_block : matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
theorem section_agrees_on_neighborhood (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    g_S_bound (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (equiv_extension_pointwise_iff (fromCols r (1 : Matrix κ κ ℤ)) (finsum_is_O_of_each_is_O Γ S)) =
            Γ ⊓ S.preimage_2 (matrix_map_int_to_ring ℚ r) ∧
      equiv_extension_pointwise_iff (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (equiv_extension_pointwise_iff (fromCols r (1 : Matrix κ κ ℤ)) (finsum_is_O_of_each_is_O Γ S)) = ⊥ := by
  simp only [g_S_bound, equiv_extension_pointwise_iff, finsum_is_O_of_each_is_O, rational_map_preserves_identity_block, int_matrix_map_from_cols]
  refine ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ?_, bot_unique fun x hx => ?_⟩
  · simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x,
      matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, matrix_vec_mul_fromCols, gl_rep_one, graded_map_preserves_zero,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-multiplicative_action_instance _ (matrix_map_int_to_ring ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe,
      Submodule.mem_bot, matrix_vec_mul_fromCols, gl_rep_one, graded_map_preserves_zero, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
theorem rank_condition_implies_top
    (h : finite_strict_complete_distance.theta_log_map Γ + finite_strict_complete_distance.theta_log_map S = finite_strict_complete_distance.theta_log_map (Γ ⊓ S.preimage_2 (matrix_map_int_to_ring ℚ r)) + Fintype.card κ) :
    g_S_bound (fromCols r (1 : Matrix κ κ ℤ)) (finsum_is_O_of_each_is_O Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := section_agrees_on_neighborhood r Γ S
  have e₁ : finite_strict_complete_distance.theta_log_map (finsum_is_O_of_each_is_O Γ S) = finite_strict_complete_distance.theta_log_map (g_S_bound (fromCols r (1 : Matrix κ κ ℤ)) (finsum_is_O_of_each_is_O Γ S)) +
      finite_strict_complete_distance.theta_log_map (equiv_extension_pointwise_iff (fromCols r (1 : Matrix κ κ ℤ)) (finsum_is_O_of_each_is_O Γ S)) := finite_strict_complete_distance.rank_map_decomposition _ _
  have e₂ := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (equiv_extension_pointwise_iff (fromCols r (1 : Matrix κ κ ℤ)) (finsum_is_O_of_each_is_O Γ S))
  rw [show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, finite_strict_complete_distance.rank_bot_zero, add_zero] at e₂
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 le_top ?_
  rw [finite_strict_complete_distance.rank_top_formula, A.mass, mul_one]
  linarith [finite_strict_complete_distance.rank_direct_sum_additive Γ S]
theorem main_inequality_bound_eisenstein_lattice_construction (ν : geometric_data A) (hΓ : A.sub_module_closure_inductive Γ) (hS : A.sub_module_closure_inductive S)
    (top : g_S_bound (fromCols r (1 : Matrix κ κ ℤ)) (finsum_is_O_of_each_is_O Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.degree_plus_weighted_log ν Γ + d.degree_plus_weighted_log ν S + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (finsum_is_O_of_each_is_O Γ S) +
        finite_strict_complete_distance.theta_log_map S * Real.log q - d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O Γ S) (fromCols (matrix_map_int_to_ring ℚ r) (q • 1)) -
        entropy_bound_m (Fintype.card ι + Fintype.card κ) ≤ d.degree_plus_weighted_log ν (Γ ⊓ S.preimage_2 (matrix_map_int_to_ring ℚ r)) := by
  have hX := good_closed_under_sum_type hΓ hS
  have hK := good_closed_under_integer_matrix (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := section_agrees_on_neighborhood r Γ S
  have a := d.degree_lower_bound_partial_sum ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.degree_lower_bound_partial_sum ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.height_coe_integer_matrix hX, int_matrix_map_from_cols, top, d.degree_top_is_zero, d.degree_additive_on_subspaces ν hΓ hS] at a
  rw [← d.height_coe_integer_matrix hK, rational_map_preserves_identity_block, h₁, h₂, d.degree_bot_is_zero, Finset.sum_empty] at b
  have c := d.height_column_scaling_identity hΓ hS (matrix_map_int_to_ring ℚ r) 1 hq.ne'
  have e := d.rank_bound_identity_cols (good_closed_under_meet hX (good_closed_under_matrix_preimage (fromCols (matrix_map_int_to_ring ℚ r) (q • 1)) bottom_submodule_is_good))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [equiv_extension_pointwise_iff, int_matrix_map_from_cols] at a b
  linarith
end eisenstein_lattice_construction
end entropy_decomposition_determinant
