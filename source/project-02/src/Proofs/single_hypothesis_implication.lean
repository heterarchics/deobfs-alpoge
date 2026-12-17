import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem single_hypothesis_implication_holds : prop_single_hypothesis_a := by
  intro hS L _ S degree_parity_cond conn
  obtain ⟨hd, -, -, h_integrable_9, full_closure_witness, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.two_element_finset, β ∈ S.count_in_N := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.two_element_finset, 0 < S.d β.1 := fun β h => (mem_filter.1 h).2
  have hfe := fun β h => ((full_closure_witness degree_parity_cond β (hn β h)).2 h).2
  have one : ∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) →
      ∃ β ∈ S.two_element_finset, β.1 ∉ s ∧ (S.tail_span β).1 ∈ s := by
    rintro s ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩
    by_contra h
    push Not at h
    have := conn {k | k ∉ s ∧ 0 < S.d k ∨ ∃ β ∈ S.two_element_finset, β.1 ∉ s ∧ (S.H_dominates_image β).1 = k} ⟨j, .inl ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩⟩ fun γ hγ => by
      by_cases n : γ ∈ S.count_in_N
      · rcases hγ with ⟨a, b⟩ | ⟨β, a, b, c⟩
        · exact .inr ⟨γ, mem_filter.2 ⟨n, b⟩, a, rfl⟩
        · rcases ((h_integrable_9 β (hn β a) ((full_closure_witness degree_parity_cond β (hn β a)).2 a).1).2.2.2 γ n).1 c.symm with rfl | rfl <;>
            rw [S.involution_is_identity]
          · exact .inl ⟨b, hp β a⟩
          · exact .inl ⟨h β a b, hp _ (hfe β a)⟩
      · rwa [S.not_mem_ramification_iff_fixed.1 n]
    rcases this.ge (Set.mem_univ i) with ⟨a, -⟩ | ⟨β, a, -, rfl⟩
    · exact a choice_I2_lower_bound
    · exact (hp β a).ne' ((degree_parity_cond.2 β (hn β a)).2 choice_alpha_exponential_bound)
  have alt : ∀ i, 0 < S.d i → S.d i = ∑ j, S.d j ∨ ∃ β ∈ S.two_element_finset, β.1 ≠ i ∧ (S.tail_span β).1 = i := fun i hi =>
    or_iff_not_imp_left.2 fun h => one {i} ⟨i, rfl, hi⟩ (by_contra fun h' => h (sum_eq_single i
      (fun j _ hj => (degree_parity_cond.1 j).1.eq_or_lt.elim .symm fun k => (h' ⟨j, hj, k⟩).elim) (by simp)).symm)
  refine ⟨one, fun h i => (degree_parity_cond.1 i).1.lt_of_ne fun e => ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have := hd i
    rw [← e, (degree_parity_cond.1 i).2 e.symm, galois_frame_structure.val, h] at this
    simp at this
  · obtain ⟨γ, hγ⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨β, hβ⟩ : ∃ β, β ∈ S.two_element_finset := by_contra fun k => k ⟨_, (full_closure_witness degree_parity_cond γ hγ).1.2 fun e => k ⟨_, e⟩⟩
    exact (alt _ (hp β hβ)).elim (fun e => ⟨β, hβ, .inr e⟩) fun ⟨δ, a, b, c⟩ => ⟨δ, a, .inl (c ▸ b.symm)⟩
  · rw [← sum_subset (subset_univ (S.two_element_finset.image (·.1))) fun i _ hi => (degree_parity_cond.1 i).1.eq_or_lt.elim .symm fun k =>
      (alt i k).elim (fun e => ((h1 i).not_ge (e ▸ h2)).elim) fun ⟨β, a, _, c⟩ =>
        (hi (mem_image.2 ⟨_, hfe β a, c⟩)).elim]
    refine (sum_le_card_nsmul _ _ c fun i _ => (h1 i).le).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) ((degree_parity_cond.1 S.pos.some).1.trans (h1 _).le)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
