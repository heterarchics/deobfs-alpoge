module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A}

private theorem mem_filtered_poly_iff_coeff {n : ℕ} {G : A[X]} :
    G ∈ filtered_polynomial_submodule F n ↔
      ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0) :=
  Iff.rfl

private theorem filtered_poly_natDegree_le {n : ℕ} {G : A[X]} (hG : G ∈ filtered_polynomial_submodule F n) :
    G.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => (mem_filtered_poly_iff_coeff.1 hG j).2 hj

private theorem filtered_poly_coeff_mem_level {n : ℕ} {G : A[X]} (hG : G ∈ filtered_polynomial_submodule F n)
    (j : ℕ) : G.coeff j ∈ F.level (n - j) := by
  rcases le_or_gt j n with h | h
  · exact (mem_filtered_poly_iff_coeff.1 hG j).1 h
  · rw [(mem_filtered_poly_iff_coeff.1 hG j).2 h]
    exact zero_mem _

theorem polynomial_filtration_from_level_closure_polynomial_filtration_monotone_multiplicative_group_3 : polynomial_filtration_from_level_closure_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro hF k A _ _ _ F
  obtain ⟨hint, house_pow_le_pow_house, -⟩ := hF k A F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine mem_filtered_poly_iff_coeff.2 fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · simp
      · simpa using F.one_mem
    · exact coeff_X_of_ne_one hj.ne'
  · refine fun n a ha => mem_filtered_poly_iff_coeff.2 fun j => ⟨fun _ => ?_, fun hj => ?_⟩
    · rw [coeff_C]
      split_ifs with h
      · subst h
        simpa using ha
      · exact zero_mem _
    · exact coeff_C_of_ne_zero (by omega)
  · refine fun n G hG => mem_filtered_poly_iff_coeff.2 fun j => ⟨fun _ => ?_, fun hj => ?_⟩
    · simpa using hint (n - j) (G.coeff j)
    · rw [coeff_map, coeff_eq_zero_of_natDegree_lt (hG.trans_lt hj), map_zero]
  · intro n b G hb hG
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (filtered_poly_natDegree_le hG))]
    refine Submodule.sum_mem _ fun j hj => ?_
    have h := F.mul_mem (filtered_poly_coeff_mem_level hG j) (house_pow_le_pow_house 1 j b hb)
    rwa [mul_one, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))] at h
  · intro n b G hb hG
    have total_coeff_degree := filtered_poly_natDegree_le hG
    refine mem_filtered_poly_iff_coeff.2 fun j => ⟨fun _ => ?_, fun hj => ?_⟩
    · rw [coeff_divByMonic_X_sub_C]
      refine Submodule.sum_mem _ fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.1 hi
      refine F.mono ?_ (F.mul_mem (house_pow_le_pow_house 1 _ b hb) (filtered_poly_coeff_mem_level hG i))
      omega
    · rw [coeff_divByMonic_X_sub_C, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
