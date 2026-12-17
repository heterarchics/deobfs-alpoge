module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

variable {ι L : Type} [Field L] {v : AbsoluteValue L ℝ} {a : ι → L}

private theorem mem_quadruple_from_ineq (ha : Function.Injective a) {κ : ℝ} {i j k l : ι}
    (exists_compatible_beta : k ≠ l) (h : v (a i - a j) ≤ κ * v (a k - a l)) : (i, j, k, l) ∈ bounded_cross_ratio_set v a κ := by
  have hpos : 0 < v (a k - a l) := v.pos (sub_ne_zero.2 (ha.ne exists_compatible_beta))
  refine ⟨exists_compatible_beta, ?_⟩
  rw [cross_ratio_quadruple, map_div₀, div_le_iff₀ hpos]
  exact h

private theorem restricted_quadruple_property [DecidableEq ι] (ha : Function.Injective a) {infinite_place_coefficient_data κ : ℝ} (hκ : infinite_place_coefficient_data ≤ κ)
    (homogeneous_submodule_as_span : ultrametric_partition_property v a infinite_place_coefficient_data) (distance_triangle_ineq : ∀ x y : L, v y ≤ infinite_place_coefficient_data * v x → v (x + y) ≤ κ * v x)
    (T : Finset ι) :
    (∀ l₁ ∈ T, ∀ l₂ ∈ T, ∀ l₃ ∈ T, ∀ l ∉ T, v (a l₁ - a l₂) ≤ infinite_place_coefficient_data * v (a l - a l₃)) →
      ∀ i ∈ T, recursive_splitting_tree (bounded_cross_ratio_set v a κ) T i := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT i hi
  rcases lt_or_ge T.card 2 with hc | hc
  · obtain rfl : T = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun x hx => Finset.card_le_one.1 (by omega) x hx i hi⟩
    exact recursive_splitting_tree.leaf i
  obtain ⟨A, h_transpose_eq, hA, h_mem_4, hsplit⟩ := homogeneous_submodule_as_span T hc
  obtain ⟨A', h_subset_7, h_subset_4, ⟨j, h_index_j⟩, h_shift_degree_eq⟩ : ∃ A' ⊆ T, i ∉ A' ∧ A'.Nonempty ∧
      ∀ l ∈ A', ∀ l' ∈ T \ A', ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ infinite_place_coefficient_data * v (a l - a l') := by
    by_cases h_compat : i ∈ A
    · refine ⟨T \ A, Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 h_compat, h_mem_4, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self h_transpose_eq]
      intro l hl l' hl' m hm m' hm'
      rw [v.map_sub (a l)]
      exact hsplit l' hl' l hl m hm m' hm'
    · exact ⟨A, h_transpose_eq, h_compat, hA, hsplit⟩
  have h_j_not_mem_t := h_subset_7 h_index_j
  have h_i_eq_t : i ∈ T \ A' := Finset.mem_sdiff.2 ⟨hi, h_subset_4⟩
  have mem {x y z w : ι} (hzw : z ≠ w) (h : v (a x - a y) ≤ infinite_place_coefficient_data * v (a z - a w)) :
      (x, y, z, w) ∈ bounded_cross_ratio_set v a κ :=
    mem_quadruple_from_ineq ha hzw (h.trans (mul_le_mul_of_nonneg_right hκ (v.nonneg _)))
  refine recursive_splitting_tree.node h_subset_7 h_subset_4 h_index_j
    ⟨fun h => h_subset_4 (h ▸ h_index_j), hi, h_j_not_mem_t, fun l hl => ?_, fun l hl => ?_⟩
    (fun l hl => ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩)
    (ih _ (Finset.sdiff_ssubset h_subset_7 ⟨j, h_index_j⟩) ?_ i h_i_eq_t)
    (ih _ ((Finset.ssubset_iff_of_subset h_subset_7).2 ⟨i, hi, h_subset_4⟩) ?_ j h_index_j)
  · exact mem (fun h => h_subset_4 (h ▸ h_index_j)) (h_shift_degree_eq j h_index_j i h_i_eq_t l hl i hi)
  · exact mem (fun h => hl (h ▸ hi)) (hT j h_j_not_mem_t i hi i hi l hl)
  · exact mem (fun h => (Finset.mem_sdiff.1 hl').2 (h ▸ hl)) (h_shift_degree_eq l hl l' hl' j h_j_not_mem_t i hi)
  · have h_u_exists := h_subset_7 hl
    refine mem_quadruple_from_ineq ha (fun h => hl' (h ▸ h_u_exists)) ?_
    have h := distance_triangle_ineq (a l' - a l) (a l - a i) (hT l h_u_exists i hi l h_u_exists l' hl')
    rwa [sub_add_sub_cancel] at h
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_u_exists : l ∈ T
    · have h_mem_14 : l ∈ A' := by
        by_contra h
        exact hl (Finset.mem_sdiff.2 ⟨h_u_exists, h⟩)
      exact h_shift_degree_eq l h_mem_14 l₃ h₃ l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1
    · exact hT l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1 l₃
        (Finset.mem_sdiff.1 h₃).1 l h_u_exists
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_u_exists : l ∈ T
    · rw [v.map_sub (a l)]
      exact h_shift_degree_eq l₃ h₃ l (Finset.mem_sdiff.2 ⟨h_u_exists, hl⟩) l₁ (h_subset_7 h₁) l₂ (h_subset_7 h₂)
    · exact hT l₁ (h_subset_7 h₁) l₂ (h_subset_7 h₂) l₃ (h_subset_7 h₃) l h_u_exists

theorem nonarchimedean_vandermonde_bound_instance_polynomial_filtration_monotone_multiplicative_group_3 : nonarchimedean_vandermonde_bound := by
  intro ι _ _ L _ v a infinite_place_coefficient_data κ ha hκ homogeneous_submodule_as_span distance_triangle_ineq i
  exact restricted_quadruple_property ha hκ homogeneous_submodule_as_span distance_triangle_ineq Finset.univ
    (fun _ _ _ _ _ _ l hl => absurd (Finset.mem_univ l) hl) i (Finset.mem_univ i)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
