module
public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private theorem nonzero_sum_has_support_subset {R ι : Type} [AddCommGroup R] [Fintype ι]
    [DecidableEq ι] (y : ι → R) (hsum : ∑ i, y i = 0) (kernel_nonzero : ∃ i, y i ≠ 0) :
    ∃ I : Finset ι, minimal_vanishing_subset y I := by
  classical
  set S : Finset ι := Finset.univ.filter (fun i => y i ≠ 0) with hS
  have h_finite_support_3 : ∑ i ∈ S, y i = 0 := by
    rw [hS, Finset.sum_filter_ne_zero]
    exact hsum
  have nonempty_set : S.Nonempty := by
    obtain ⟨i, hi⟩ := kernel_nonzero
    exact ⟨i, by simp [hS, hi]⟩
  set C : Finset (Finset ι) :=
    S.powerset.filter (fun J => J.Nonempty ∧ ∑ i ∈ J, y i = 0) with hC
  have c_ne_top : C.Nonempty := ⟨S, by simp [hC, nonempty_set, h_finite_support_3]⟩
  obtain ⟨I, destructured_hyp, h_min_image⟩ := C.exists_min_image Finset.card c_ne_top
  simp only [hC, Finset.mem_filter, Finset.mem_powerset] at destructured_hyp
  obtain ⟨hIS, h_card_bound_12, h_sum_degree_bound⟩ := destructured_hyp
  have hnz : ∀ i ∈ I, y i ≠ 0 := fun i hi => by
    have := hIS hi
    simpa [hS] using this
  refine ⟨I, ?_, hnz, h_sum_degree_bound, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by
      have := h_card_bound_12.card_pos
      omega)
    exact hnz i (Finset.mem_singleton_self i) (by simpa using h_sum_degree_bound)
  · intro J hJI j_nonzero h_kernel_4
    have hJC : J ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJI.subset.trans hIS, j_nonzero, h_kernel_4⟩
    have h1 := h_min_image J hJC
    have h2 := Finset.card_lt_card hJI
    omega

private theorem support_subset_congr {R ι : Type} [AddCommGroup R] {y z : ι → R}
    {I : Finset ι} (h : ∀ i ∈ I, y i = z i) (hy : minimal_vanishing_subset y I) :
    minimal_vanishing_subset z I := by
  obtain ⟨hcard, hnz, hsum, exists_orthogonal_nilpotent_element⟩ := hy
  refine ⟨hcard, fun i hi => ?_, ?_, fun J left_kernel_of_one_minus_eps j_nonzero => ?_⟩
  · rw [← h i hi]
    exact hnz i hi
  · rw [← Finset.sum_congr rfl h]
    exact hsum
  · rw [← Finset.sum_congr rfl fun i hi => h i (left_kernel_of_one_minus_eps.subset hi)]
    exact exists_orthogonal_nilpotent_element J left_kernel_of_one_minus_eps j_nonzero

private theorem zero_sum_partition_exists {R ι : Type} [AddCommGroup R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] (n : ℕ) :
    ∀ y : ι → R, (Finset.univ.filter (fun i => y i ≠ 0)).card = n → ∑ i, y i = 0 →
      ∃ P : Finset (Finset ι), (∀ I ∈ P, minimal_vanishing_subset y I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hcard hsum
  by_cases kernel_nonzero : ∃ i, y i ≠ 0
  swap
  · push Not at kernel_nonzero
    exact ⟨∅, by simp, by simp, fun i hi => absurd (kernel_nonzero i) hi⟩
  obtain ⟨I, hI⟩ := nonzero_sum_has_support_subset y hsum kernel_nonzero
  have h_card_bound_17 := hI.1
  have h_mem_filter_6 := hI.2.1
  have h_sum_degree_bound := hI.2.2.1
  set y' : ι → R := fun i => if i ∈ I then 0 else y i with hy'
  have hsplit : ∀ i, y i = y' i + if i ∈ I then y i else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hy', hi]
  have hsum' : ∑ i, y' i = 0 := by
    have h1 : ∑ i, y i = ∑ i, y' i + ∑ i ∈ I, y i := by
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [h1, h_sum_degree_bound, add_zero] at hsum
    exact hsum
  have hlt : (Finset.univ.filter (fun i => y' i ≠ 0)).card < n := by
    rw [← hcard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨j, by simp [h_mem_filter_6 j hj], by simp [hy', hj]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h : i ∈ I
      · simp [hy', h] at hi
      · simpa [hy', h] using hi
  obtain ⟨P', h_poly, path_membership, h_inductive_result_4⟩ := ih _ hlt y' rfl hsum'
  have hout : ∀ J ∈ P', ∀ j ∈ J, j ∉ I := by
    intro J left_kernel_of_one_minus_eps j hj radical_mem
    exact (h_poly J left_kernel_of_one_minus_eps).2.1 j hj (by simp [hy', radical_mem])
  have h_log_height_bound_16 : ∀ J ∈ P', ∀ j ∈ J, y' j = y j := by
    intro J left_kernel_of_one_minus_eps j hj
    simp [hy', hout J left_kernel_of_one_minus_eps j hj]
  refine ⟨insert I P', ?_, ?_, ?_⟩
  · intro J left_kernel_of_one_minus_eps
    rcases Finset.mem_insert.mp left_kernel_of_one_minus_eps with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
    · rw [left_kernel_of_one_minus_eps]
      exact hI
    · exact support_subset_congr (h_log_height_bound_16 J left_kernel_of_one_minus_eps) (h_poly J left_kernel_of_one_minus_eps)
  · intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with hA | hA <;> rcases Finset.mem_insert.mp hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [hA]
      exact Finset.disjoint_left.mpr fun j radical_mem h_valuation_bound_13 => hout B hB j h_valuation_bound_13 radical_mem
    · rw [hB]
      exact Finset.disjoint_left.mpr fun j h_is_integral_9 radical_mem => hout A hA j h_is_integral_9 radical_mem
    · exact path_membership A hA B hB hAB
  · intro i hi
    by_cases h_upper_bound_12 : i ∈ I
    · exact ⟨I, Finset.mem_insert_self I P', h_upper_bound_12⟩
    · obtain ⟨J, left_kernel_of_one_minus_eps, h_not_mem⟩ := h_inductive_result_4 i (by simp [hy', h_upper_bound_12, hi])
      exact ⟨J, Finset.mem_insert_of_mem left_kernel_of_one_minus_eps, h_not_mem⟩

theorem zero_sum_admits_disjoint_nonzero_partition : zero_sum_disjoint_partition := by
  unfold zero_sum_disjoint_partition
  intro R _ ι _ _ y hsum
  classical
  exact zero_sum_partition_exists _ y rfl hsum

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
