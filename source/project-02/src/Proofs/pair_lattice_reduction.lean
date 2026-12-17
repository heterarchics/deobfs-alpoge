import Proofs.submodule_rank_pair_property
import Proofs.valuation_submodule_pair

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module
open scoped Classical

theorem pair_main_theorem_pair_lattice_reduction_properties_2 : lattice_axioms_implies_separating_functionals := by
  intro hL k F _ _ _ _ U E E₀ hU hdim
  have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := F)
  have hbot : ¬ U ≤ ⊥ := by
    intro h
    rw [le_bot_iff] at h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨s', h_surj_witness_3, place_pos, surj_units_result⟩ := pair_valuation_submodule.surj_units_and_elements hL hU E.support ⊥ hbot
  rw [Submodule.mem_bot] at place_pos
  have hTfin : {P : valuation_subring_data_reduced_basis_valuation k F | P.to_fin_conversion s' ≠ -E P}.Finite := by
    apply ((hL.valuation_finite_support_3 k F s' place_pos).union E.support.finite_toSet).subset
    intro P hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h hP
    exact hP (by rw [h.1, h.2, neg_zero])
  have h_deformation : ¬ U ≤ Submodule.span k {s'} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton place_pos] at h1
    omega
  obtain ⟨s₀, h_surj_witness, hs₀s, h_surj_witness_2⟩ := pair_valuation_submodule.surj_units_and_elements hL hU hTfin.toFinset _ h_deformation
  have s_ne_zero : s₀ ≠ 0 := fun h => hs₀s (h ▸ Submodule.zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f, f = s₀ / s' := ⟨_, rfl⟩
  have hnc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    apply hs₀s
    have h_s0_eq : s₀ = c • s' := by rw [Algebra.smul_def, ← hc, hf, div_mul_cancel₀ _ place_pos]
    rw [h_s0_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s')
  obtain ⟨D, hD⟩ := hL.exists_derivation_unit k F f hnc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Frame k F, Φ.D = D := ⟨⟨f, D, hD⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset
    ((E.support ∪ E₀.support ∪ Φ.K.support).image fun P => P.val f)
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ - c • s' := ⟨_, rfl⟩
  have f_minus_c_ne_zero : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hss : s = s' * (f - algebraMap k F c) := by
    rw [hs, hf, Algebra.smul_def]
    field_simp
  have hs0 : s ≠ 0 := by
    rw [hss]
    exact mul_ne_zero place_pos f_minus_c_ne_zero
  have existence_special_eigenvector : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion s + E P = 0 ∨
      (P.to_fin_conversion s + E P = 1 ∧ E P = 0 ∧ E₀ P = 0 ∧ P.to_fin_conversion s' = 0) := by
    intro P
    have upper_tail_sup_bound_2 : P.upper_tail_sup (-E P) s' := (hL.valuation_ring_membership k F E s').1 (hU.1 h_surj_witness_3) P
    have h_upper_tail_sup_2 : P.upper_tail_sup (-E P) s₀ := (hL.valuation_ring_membership k F E s₀).1 (hU.1 h_surj_witness) P
    by_cases hT : P.to_fin_conversion s' = -E P
    · have hinv : P.upper_tail_sup (E P) s'⁻¹ :=
        Or.inr (by rw [P.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio place_pos, hT, neg_neg])
      have hfge : P.upper_tail_sup 0 f := by
        have h := P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio h_upper_tail_sup_2 hinv
        rw [hf, div_eq_mul_inv]
        simpa using h
      have h_last_witness_2 : P.to_fin_conversion s = -E P + P.to_fin_conversion (f - algebraMap k F c) := by
        rw [hss, hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ place_pos f_minus_c_ne_zero, hT]
      by_cases h_s_c_ne_zero : P.val f = c
      · right
        have hnot : P ∉ E.support ∪ E₀.support ∪ Φ.K.support :=
          fun hm => hc (Finset.mem_image.mpr ⟨P, hm, h_s_c_ne_zero⟩)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        obtain ⟨⟨hE, h_disjoint_surj_2⟩, hK⟩ := hnot
        have h1 : 1 ≤ P.to_fin_conversion (f - algebraMap k F c) := by
          rcases P.val_residue_exists hL.val_residue_approx hfge with h | h
          · rw [h_s_c_ne_zero] at h
            exact absurd h f_minus_c_ne_zero
          · rwa [h_s_c_ne_zero] at h
        have hD1 : Φ.D (f - algebraMap k F c) = 1 := by
          rw [hΦ, map_sub, hD, Derivation.map_algebraMap, sub_zero]
        have h2 := pair_valuation_submodule.valuation_one_from_frame_condition hL Φ P f_minus_c_ne_zero hD1 h1 hK
        exact ⟨by omega, hE, h_disjoint_surj_2, by omega⟩
      · left
        have hsplit : f - algebraMap k F c =
            algebraMap k F (P.val f - c) + (f - algebraMap k F (P.val f)) := by
          rw [map_sub]
          ring
        have h_tensor_nonzero : P.val f - c ≠ 0 := sub_ne_zero.mpr h_s_c_ne_zero
        have h2 := (pair_valuation_submodule.valuation_add_eq_min hL P (n := 0) ((map_ne_zero _).mpr h_tensor_nonzero)
          (hL.trivial_on_base k F P _ h_tensor_nonzero) (by simpa using P.val_residue_exists hL.val_residue_approx hfge)).2
        rw [← hsplit] at h2
        omega
    · left
      have hP : P ∈ hTfin.toFinset := by simpa using hT
      have h0 := h_surj_witness_2 P hP
      have h' : P.upper_tail_sup (-E P + 1) s' := by
        rcases upper_tail_sup_bound_2 with h | h
        · exact absurd h place_pos
        · exact Or.inr (by omega)
      have hgt : P.upper_tail_sup (-E P + 1) (-(c • s')) := by
        apply P.val_neg_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio
        rw [Algebra.smul_def]
        simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hL.trivial_on_base c) h'
      have h2 := (pair_valuation_submodule.valuation_add_eq_min hL P s_ne_zero h0 hgt).2
      rw [hs, sub_eq_add_neg, h2]
      omega
  have gauss_valuation_on_polynomials : ∀ P, property_closed_under_division k s P = P.to_fin_conversion s := valuation_agrees_with hL.valuation_finite_support_3 hs0
  refine ⟨s, ?_, s', h_surj_witness_3, (property_closed_under_division k s + E).support, hs0, place_pos, ?_, ?_⟩
  · rw [hs]
    exact U.sub_mem h_surj_witness (U.smul_mem c h_surj_witness_3)
  · have total_coeff_degree : (property_closed_under_division k s + E).degree_2 = E.degree_2 := by
      rw [divisor_data.add_is_additive, hL.valuation_sep k F s hs0, zero_add]
    rw [← total_coeff_degree, divisor_data.degree_2, Finsupp.sum, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, gauss_valuation_on_polynomials] at hP
    simp only [Pi.add_apply, gauss_valuation_on_polynomials]
    rcases existence_special_eigenvector P with h | h
    · exact absurd h hP
    · exact h.1.symm
  · intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, gauss_valuation_on_polynomials] at hP
    rcases existence_special_eigenvector P with h | h
    · exact absurd h hP
    · exact ⟨h.2.2.1, by omega, h.2.2.2⟩

end bounded_height_framework.reduced_basis_valuation.Pair
