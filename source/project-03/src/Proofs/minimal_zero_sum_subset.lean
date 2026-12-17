module
public import Proofs.schmidt_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem minimal_zero_sum_subset_instance : minimal_zero_sum_subset := by
  intro K _ k y hsum hy
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  let P : Finset (Fin k) → Prop := fun I => I.Nonempty ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0
  have h₀ : P (Finset.univ.filter fun i => y i ≠ 0) := by
    refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩,
      fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  obtain ⟨I, hI, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨h_card_bound_12, h_mem_filter_6, h_sum_degree_bound⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, h_mem_filter_6, h_sum_degree_bound, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := h_card_bound_12.card_pos; omega)
    rw [Finset.sum_singleton] at h_sum_degree_bound
    exact h_mem_filter_6 i (Finset.mem_singleton_self i) h_sum_degree_bound
  · intro J left_kernel_of_one_minus_eps j_nonzero h_kernel_4
    have hJP : P J := ⟨j_nonzero, fun i hi => h_mem_filter_6 i (left_kernel_of_one_minus_eps.subset hi), h_kernel_4⟩
    have h₁ := exists_orthogonal_nilpotent_element J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card left_kernel_of_one_minus_eps
    omega

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
