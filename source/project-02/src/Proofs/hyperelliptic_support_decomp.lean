import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem hyperelliptic_support_decomposition_implication : inter_implication_b := by
  intro k l hF L Ω F _ _ _ _ _ _ t ht X b S M hM ι _ s Φ hs hΦ
  have hC := k.def_X
  obtain ⟨r1, r2⟩ := l.rings L Ω F t ht X b S M hM
  obtain ⟨f1, -⟩ := hF L Ω F t ht ι s hs.1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs.1
  have hg : ∀ β, epsilon_select_normalizing_element M s β ≠ 0 ∧ epsilon_select_normalizing_element M s β ∈ Set.range s ∧ ∀ j, s j / epsilon_select_normalizing_element M s β ∈ M.computable_with_exp_bound β := fun β => by
    refine Classical.epsilon_spec (p := fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.computable_with_exp_bound β) ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (valuation_subring_from_beta M β).valuation (s i))
      ⟨i₀, Finset.mem_univ _⟩
    have hp : 0 < (valuation_subring_from_beta M β).valuation (s i) :=
      lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))
    refine ⟨s i, (map_ne_zero _).1 hp.ne', ⟨i, rfl⟩, fun j => (hΦ _ (hs.2 j i) β).elim id fun h => ?_⟩
    have := ((r2 β).2.2.2 _ h).2.2.1
    rw [inv_inv] at this
    refine this (((valuation_subring_from_beta M β).valuation_le_one_iff _).1 ?_)
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) zero_le'
  have frame_derivative_formula : ∀ β : S.dependent_pair_type, M.v β.1 (epsilon_select_normalizing_element M s β) = Finset.univ.sup fun e => M.v β.1 (s e) := fun β => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg β
    refine le_antisymm (hi ▸ Finset.le_sup (f := fun e => M.v β.1 (s e)) (Finset.mem_univ i))
      (Finset.sup_le fun e _ => ?_)
    have := (h2 e).2.1
    rwa [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 h0))] at this
  have ho : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.to_fin_conversion (epsilon_select_normalizing_element M s (M.sp x)) = low s x := fun x => by
    obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    obtain ⟨-, a1, ⟨j, hj, a2⟩, -⟩ := f1 x
    have a3 := (h2 j).1 x (M.over_sp_valuation x)
    have a_le_t_minus_invR_times_J_with_Q := a1 i
    rw [hi, x.iff_le_valuation h0] at a_le_t_minus_invR_times_J_with_Q
    rw [x.iff_le_valuation (div_ne_zero hj h0), x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hj h0] at a3
    omega
  have hG : gauss_valuation_nondegeneracy M (epsilon_select_normalizing_element M s) := by
    refine ⟨fun β => (hg β).1, fun β => ?_, fun i P P' => (frame_derivative_formula ⟨i, P⟩).trans (frame_derivative_formula ⟨i, P'⟩).symm,
      (neg_low_s Ω s).finite_support.subset fun x hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hg (S.H_dominates_image β)).2.1
      exact hj ▸ (hg β).2.2 j
    · rw [Set.mem_setOf_eq, ho] at hx
      simpa [(f1 x).1] using hx
  obtain ⟨one_le_I1, three_le_two_pow_I1, -⟩ := l.one L Ω F t ht X b S M hM _ hG
  refine ⟨hG, ?_, fun β => (hg β).2, fun i => ?_, fun x => ?_⟩
  · ext x
    rw [one_le_I1 x _ (M.over_sp_valuation x), ho, (f1 x).1]
  · obtain ⟨P⟩ := (hC.infinitely_many_valuations_2 L (S.K i)).nonempty
    obtain ⟨e, he⟩ := (hg ⟨i, P⟩).2.1
    exact ⟨(l.deg L Ω F t ht X b S M hM _ hG).2.2 (s e) (fun β => (hg β).2.2 e) i
      (he ▸ (three_le_two_pow_I1 ⟨i, P⟩).2.2.1.symm), (three_le_two_pow_I1 ⟨i, P⟩).2.2.1.trans (frame_derivative_formula ⟨i, P⟩)⟩
  · obtain ⟨h0, ⟨i, hi⟩, h2⟩ := hg (M.sp x)
    refine le_antisymm (Finset.sup_le fun e _ => ?_)
      (hi ▸ Finset.le_sup (f := fun e => b.1 (x.val (s e / x.frame_K_of_other_place ^ low s x))) (Finset.mem_univ i))
    obtain ⟨a1, a2⟩ := ((r1 x).1 _).1 ((r1 x).2.2.2 _ (M.over_sp_valuation x) _ (h2 e)).1
    have a3 := (normalized_element_properties hC x h0).2.1
    rw [ho] at a3
    rw [← div_mul_div_cancel₀ h0, x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx a1 (Or.inr a3.ge), map_mul]
    exact mul_le_of_le_one_left' a2

end bounded_height_framework.scheme_height_bounds.Inter
