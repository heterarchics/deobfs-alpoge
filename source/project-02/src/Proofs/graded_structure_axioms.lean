import Proofs.graded_trace_commutator

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

namespace g_index_subtraction_lemmas

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] (Y : zeta_function_structure k A B)

theorem graded_downward_closed {β : B} {i i' : ℤ} {f : A} (h : Y.G β i f) (hi : i' ≤ i) : Y.G β i' f :=
  fun l hl => h l (lt_of_lt_of_le hl hi)

theorem g_respects_subtraction {β : B} {i : ℤ} {f g : A} (hf : Y.G β i f) (hg : Y.G β i g) : Y.G β i (f - g) :=
  fun l hl => by simp [hf l hl, hg l hl]

theorem injective_g_index_subtraction_lemmas {i j : ℕ} (h : neg_index_shift i = neg_index_shift j) : i = j := by
  unfold neg_index_shift at h; omega

theorem g_exists_index (β : B) (f : A) : ∃ i, Y.G β i f := by
  let S := (Y.fin f).toFinset
  let M := S.sup (fun x => x.2)
  refine ⟨-(M : ℤ) - 1, fun l hl => ?_⟩
  by_contra kernel_nonzero
  have hmem : (β, (-l - 1).toNat) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    simp only [Function.mem_support]
    have : neg_index_shift (-l - 1).toNat = l := by unfold neg_index_shift; omega
    rw [this]; exact kernel_nonzero
  have := Finset.le_sup (f := fun x : B × ℕ => x.2) hmem
  simp only at this
  omega

theorem transition_sum_vanishes {β : B} {lo hi : ℤ} {f : A} (h : Y.G β lo f) :
    Y.G β hi (f - ∑ l ∈ Finset.Ico lo hi, Y.c β l f • Y.t β l) := by
  intro l' hl'
  simp only [map_sub, map_sum, map_smul, Y.dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hm : l' ∈ Finset.Ico lo hi
  · simp [hm]
  · have : l' < lo := by
      by_contra h2; exact hm (Finset.mem_Ico.2 ⟨by omega, hl'⟩)
    simp [hm, h l' this]

theorem g_zero_after_full_subtraction (β : B) (f : A) :
    Y.G β 0 (f - ∑ x ∈ (Y.q_cross_term f).support.filter (fun x => x.1 = β), Y.q_cross_term f x • Y.t x.1 (neg_index_shift x.2)) := by
  intro l hl
  have hl' : neg_index_shift (-l - 1).toNat = l := by unfold neg_index_shift; omega
  rw [← hl']
  set j := (-l - 1).toNat
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single (β, j)]
  · simp [Y.dual, zeta_function_structure.dual_basis_finsupp_eval]
  · intro x hx kernel_nonzero
    have h1 : x.1 = β := (Finset.mem_filter.1 hx).2
    have h2 : x.2 ≠ j := fun h => kernel_nonzero (Prod.ext h1 h)
    have : Y.c β (neg_index_shift j) (Y.t x.1 (neg_index_shift x.2)) = 0 := by
      rw [h1, Y.dual]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun h => h2 (injective_g_index_subtraction_lemmas h).symm
    rw [this, mul_zero]
  · intro hn
    have : Y.q_cross_term f (β, j) = 0 := by
      by_contra h0
      exact hn (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, rfl⟩)
    rw [this, zero_mul]

end g_index_subtraction_lemmas

open g_index_subtraction_lemmas in
theorem graded_structure_axioms_hold : graded_structure_renamed := by
  intro k A B _ _ _ Y
  refine ⟨g_exists_index Y, ?_, ?_⟩
  · intro T T'
    apply Finsupp.lhom_ext
    intro x a
    simp [zeta_function_structure.component_eval_map, Finsupp.filter_add]
  intro T D N b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D' N' hD hN
    refine ⟨fun β i f hf => graded_downward_closed Y (b.1 β i f hf) (by omega), fun β hβ f hf => b.2 β ?_ f hf⟩
    exact fun h => hβ (hD h)
  · intro T' b'
    refine ⟨fun β i f hf => ?_, fun β hβ f hf => ?_⟩
    · have h1 := b.1 β _ _ (b'.1 β i f hf)
      have h2 := b'.1 β _ _ (b.1 β i f hf)
      have := g_respects_subtraction Y h1 h2
      refine graded_downward_closed Y this (le_of_eq (by push_cast; ring))
    · exact g_respects_subtraction Y (b.2 β hβ _ (b'.2 β hβ f hf)) (b'.2 β hβ _ (b.2 β hβ f hf))
  · intro β j lo hi f hf hj
    have hg := b.1 β hi _ (transition_sum_vanishes Y (hi := hi) hf)
    have h0 := hg j (by omega)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, zeta_function_structure.m, mul_comm]
  · intro f β i hi
    have h0 := hi _ (g_zero_after_full_subtraction Y β f)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [zeta_function_structure.dual_basis_finsupp_eval]
    simp only
    rw [h0, map_sum, map_sum, zeta_function_structure.component_eval_map, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_smul, smul_eq_mul, Finsupp.smul_apply, Finsupp.filter_apply, zeta_function_structure.dual_basis_finsupp_eval]
    by_cases hx : x.1 = β
    · subst hx; simp
    · simp [hx, Ne.symm hx]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
