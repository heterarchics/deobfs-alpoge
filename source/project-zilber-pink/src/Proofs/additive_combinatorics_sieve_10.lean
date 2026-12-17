module
public import Proofs.capped_ratio_index
public import Proofs.zmod_lift_injective

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

abbrev index_finset_additive_combinatorics_sieve (H N' : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := {trace_JAJA H 0, trace_JAJA N' 1, trace_JAJA N' 2}

abbrev coordinate_type (H N' : ℕ) : Type := (m : index_finset_additive_combinatorics_sieve H N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))

theorem size_of {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : class_with_size_at_least_two.size (trace_JAJA q l) = q := by
  show (trace_JAJA q l).1 + 2 = q
  simp only [trace_JAJA]
  omega

theorem size_positive_additive_combinatorics_sieve (m : pair_index_type_entropy_decomposition_determinant) : 0 < class_with_size_at_least_two.size m := by
  show 0 < m.1 + 2
  omega

variable {H N' : ℕ}

theorem zero_label_in_index_set : trace_JAJA H 0 ∈ index_finset_additive_combinatorics_sieve H N' := Finset.mem_insert_self _ _

theorem one_label_in_index_set : trace_JAJA N' 1 ∈ index_finset_additive_combinatorics_sieve H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem two_label_in_index_set : trace_JAJA N' 2 ∈ index_finset_additive_combinatorics_sieve H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def first_coordinate (x : coordinate_type H N') : ℤ := ((x ⟨trace_JAJA H 0, zero_label_in_index_set⟩ : ℕ) : ℤ)

def second_coordinate_additive_combinatorics_sieve (x : coordinate_type H N') : ℤ := ((x ⟨trace_JAJA N' 1, one_label_in_index_set⟩ : ℕ) : ℤ)

def third_coordinate (x : coordinate_type H N') : ℤ := ((x ⟨trace_JAJA N' 2, two_label_in_index_set⟩ : ℕ) : ℤ)

def linear_combination_first_second (x : coordinate_type H N') : ℤ := first_coordinate x + (H : ℤ) * second_coordinate_additive_combinatorics_sieve x

def difference_of_second_and_third_coordinates (x : coordinate_type H N') : ℤ := third_coordinate x - second_coordinate_additive_combinatorics_sieve x

def shifted_component_additive_combinatorics_sieve (v : ℤ) (x : coordinate_type H N') : ℤ := linear_combination_first_second x + v * difference_of_second_and_third_coordinates x

theorem first_coord_bounded (hH : 2 ≤ H) (x : coordinate_type H N') : 0 ≤ first_coordinate x ∧ first_coordinate x < H := by
  have h : ((x ⟨trace_JAJA H 0, zero_label_in_index_set⟩ : ℕ)) < H := lt_of_lt_of_eq (x ⟨trace_JAJA H 0, zero_label_in_index_set⟩).isLt (size_of hH 0)
  unfold first_coordinate
  omega

theorem second_coord_bounded (hN : 2 ≤ N') (x : coordinate_type H N') : 0 ≤ second_coordinate_additive_combinatorics_sieve x ∧ second_coordinate_additive_combinatorics_sieve x < N' := by
  have h : ((x ⟨trace_JAJA N' 1, one_label_in_index_set⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨trace_JAJA N' 1, one_label_in_index_set⟩).isLt (size_of hN 1)
  unfold second_coordinate_additive_combinatorics_sieve
  omega

theorem third_coord_bounded (hN : 2 ≤ N') (x : coordinate_type H N') : 0 ≤ third_coordinate x ∧ third_coordinate x < N' := by
  have h : ((x ⟨trace_JAJA N' 2, two_label_in_index_set⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨trace_JAJA N' 2, two_label_in_index_set⟩).isLt (size_of hN 2)
  unfold third_coordinate
  omega

theorem lift_vector_vanishes_at_evaluation_point {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : saturation_set) : inv_apply_2 (submodule_finite_support_basis q l) o = ((o (trace_JAJA q l) : ℕ) : ℤ) := by
  unfold inv_apply_2 submodule_finite_support_basis
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (o (trace_JAJA q l)).isLt (size_of hq l))]

theorem first_coord_via_embedding (hH : 2 ≤ H) (hN : 2 ≤ N') (o : saturation_set) : weighted_index_function_def H N' o = linear_combination_first_second (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) := by
  unfold weighted_index_function_def linear_combination_first_second first_coordinate second_coordinate_additive_combinatorics_sieve
  rw [lift_vector_vanishes_at_evaluation_point hH, lift_vector_vanishes_at_evaluation_point hN]
  rfl

theorem third_coord_via_embedding (hN : 2 ≤ N') (o : saturation_set) : difference_index_function_def N' o = difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) := by
  unfold difference_index_function_def difference_of_second_and_third_coordinates second_coordinate_additive_combinatorics_sieve third_coordinate
  rw [lift_vector_vanishes_at_evaluation_point hN, lift_vector_vanishes_at_evaluation_point hN]
  rfl

def reconstruct_element (H N' : ℕ) (r a a' : ℤ) : coordinate_type H N' := fun m =>
  ⟨((if (m : pair_index_type_entropy_decomposition_determinant) = trace_JAJA H 0 then r else if (m : pair_index_type_entropy_decomposition_determinant) = trace_JAJA N' 1 then a else a') %
      (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant) : ℤ)).toNat, by
    have h1 := size_positive_additive_combinatorics_sieve (m : pair_index_type_entropy_decomposition_determinant)
    have h2 := Int.emod_nonneg (if (m : pair_index_type_entropy_decomposition_determinant) = trace_JAJA H 0 then r else if (m : pair_index_type_entropy_decomposition_determinant) = trace_JAJA N' 1 then a else a')
      (show (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant) : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (if (m : pair_index_type_entropy_decomposition_determinant) = trace_JAJA H 0 then r else if (m : pair_index_type_entropy_decomposition_determinant) = trace_JAJA N' 1 then a else a')
      (show (0 : ℤ) < class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant) by omega)
    omega⟩

theorem mod_toNat_of_lt {k s : ℕ} (h : k < s) : (((k : ℤ) % (s : ℤ)).toNat) = k := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast k

theorem reconstruct_roundtrip (x : coordinate_type H N') : reconstruct_element H N' (first_coordinate x) (second_coordinate_additive_combinatorics_sieve x) (third_coordinate x) = x := by
  have eval_sum_result : trace_JAJA N' 1 ≠ trace_JAJA H 0 := by
    intro h
    have h' := congrArg (fun n : pair_index_type_entropy_decomposition_determinant => n.2) h
    simp only [trace_JAJA] at h'
    omega
  have h_pow_le_pow_30 : trace_JAJA N' 2 ≠ trace_JAJA H 0 := by
    intro h
    have h' := congrArg (fun n : pair_index_type_entropy_decomposition_determinant => n.2) h
    simp only [trace_JAJA] at h'
    omega
  have h21 : trace_JAJA N' 2 ≠ trace_JAJA N' 1 := by
    intro h
    have h' := congrArg (fun n : pair_index_type_entropy_decomposition_determinant => n.2) h
    simp only [trace_JAJA] at h'
    omega
  funext m
  obtain ⟨m, hm⟩ := m
  apply Fin.ext
  have hm' := hm
  simp only [index_finset_additive_combinatorics_sieve, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hlt := (x ⟨m, hm⟩).isLt
  rcases hm' with rfl | rfl | rfl
  · dsimp only [reconstruct_element]
    rw [if_pos rfl]
    exact mod_toNat_of_lt hlt
  · dsimp only [reconstruct_element]
    rw [if_neg eval_sum_result, if_pos rfl]
    exact mod_toNat_of_lt hlt
  · dsimp only [reconstruct_element]
    rw [if_neg h_pow_le_pow_30, if_neg h21]
    exact mod_toNat_of_lt hlt

theorem reconstruct_from_div_mod (hH : 2 ≤ H) (x : coordinate_type H N') :
    reconstruct_element H N' (linear_combination_first_second x % H) (linear_combination_first_second x / H) (linear_combination_first_second x / H + difference_of_second_and_third_coordinates x) = x := by
  obtain ⟨h0, h1⟩ := first_coord_bounded hH x
  have h_alg_indep_apply : (H : ℤ) ≠ 0 := by omega
  have hr : linear_combination_first_second x % H = first_coordinate x := by
    unfold linear_combination_first_second
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have ha : linear_combination_first_second x / H = second_coordinate_additive_combinatorics_sieve x := by
    unfold linear_combination_first_second
    rw [Int.add_mul_ediv_left _ _ h_alg_indep_apply, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [hr, ha, show second_coordinate_additive_combinatorics_sieve x + difference_of_second_and_third_coordinates x = third_coordinate x by unfold difference_of_second_and_third_coordinates; ring]
  exact reconstruct_roundtrip x

end additive_combinatorics_sieve
