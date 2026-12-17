import Proofs.orthogonal_matrix_transform

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : finite_intermediate_fields L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem galois_equiv_preserves_relation (hM : integral_valuation_structure L t) {j : V ≃+ V'} {ν : ring_hom_data L t → V → ℝ≥0} {ν' : ring_hom_data L t → V' → ℝ≥0}
    {e : Fin r → V} (h_const_apply : admissible_pair_structure N σ j ν ν' e) {b : ring_hom_data L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) (h_witness_3 : orthogonal_basis b.1 (ν b) fun i => ∑ l, H i l • e l) :
    orthogonal_basis b.1 (ν' b) fun i => j (∑ l, H i l • e l) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  obtain ⟨γ, hγ⟩ := hM.conj N b b' fun a ha => by rw [hb' a, hcol a ha]
  intro a
  have hj : ∑ i, a i • j (∑ l, H i l • e l) = j (∑ i, σ.symm (a i) • ∑ l, H i l • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_const_apply.aeval_intertwining, AlgEquiv.apply_symm_apply]
  rw [hj, h_const_apply.conj b b' hb', number_field_p_adic_transfer.build_frame h_const_apply.analytic_clear_denominator hH γ b b' hγ, h_witness_3]
  congr 1
  funext i
  rw [← hγ, hb', AlgEquiv.apply_symm_apply]

theorem algebra_map_in_neighborhood (N : finite_intermediate_fields L t) (l : L) : algebraMap L Ω l ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩

theorem valuation_exponential_bound_orthogonal_family_matrix_transform (hM : integral_valuation_structure L t) {b : ring_hom_data L t} {w : Ω} (hw : neg_log (b.1 w) = b.stdBasis_x N) :
    0 < b.1 w ∧ b.1 w < 1 ∧ ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-b.stdBasis_x N) := by
  have hpos := (hM.pair_AD_satisfies N b).1
  have h0 : b.1 w ≠ 0 := by
    intro h
    rw [h, valuation_zero_eq_zero_reduced_basis_valuation] at hw
    linarith
  have hp : (0 : ℝ) < b.1 w := by exact_mod_cast pos_iff_ne_zero.mpr h0
  have nonvanishing_log_representation : Real.log (b.1 w) = -b.stdBasis_x N := by
    unfold neg_log at hw
    linarith
  refine ⟨pos_iff_ne_zero.mpr h0, ?_, ?_⟩
  · have : Real.log (b.1 w) < 0 := by linarith
    exact_mod_cast (Real.log_neg_iff hp).mp this
  · rw [← nonvanishing_log_representation, Real.exp_log hp]

theorem valuation_difference_bound_orthogonal_family_matrix_transform (hM : integral_valuation_structure L t) {b : ring_hom_data L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {w : Ω}
    (hw : neg_log (b.1 w) = b.stdBasis_x N) {c : Ω} (hc : c ∈ N.1) (hc1 : b.1 c ≤ 1) : b.1 (σ c - c) ≤ b.1 w := by
  obtain ⟨l, hl⟩ := hM.residue b c hc1
  have h_sigma_fix : σ (algebraMap L Ω l) = algebraMap L Ω l := σ.commutes ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩
  have hmN : c - algebraMap L Ω l ∈ N.1 := sub_mem hc (algebra_map_in_neighborhood N l)
  have hs : σ c - c = σ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, h_sigma_fix]
    ring
  have key : b.1 (c - algebraMap L Ω l) ≤ b.1 w := by
    by_cases hm0 : c - algebraMap L Ω l = 0
    · rw [hm0, Valuation.map_zero]
      exact zero_le
    obtain ⟨h_ne_zero_8, -, -⟩ := valuation_exponential_bound_orthogonal_family_matrix_transform hM hw
    obtain ⟨hunit, -, h_nonzero_conductor⟩ := hM.pair_AD_satisfies N b
    obtain ⟨n, hn⟩ := h_nonzero_conductor _ hmN
    have hp : (0 : ℝ) < b.1 (c - algebraMap L Ω l) := by
      exact_mod_cast pos_iff_ne_zero.mpr ((b.1.ne_zero_iff).mpr hm0)
    have hlt : Real.log (b.1 (c - algebraMap L Ω l)) < 0 :=
      Real.log_neg hp (by exact_mod_cast hl)
    have hn1 : (1 : ℝ) ≤ n := by
      have h1 : (0 : ℝ) < n * b.stdBasis_x N := by
        rw [← hn]
        unfold neg_log
        linarith
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hunit.le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h2)
    have hle : neg_log (b.1 w) ≤ neg_log (b.1 (c - algebraMap L Ω l)) := by
      rw [hw, hn]
      nlinarith
    have hle' : Real.log (b.1 (c - algebraMap L Ω l)) ≤ Real.log (b.1 w) := neg_le_neg_iff.mp hle
    exact_mod_cast (Real.log_le_log_iff hp (by exact_mod_cast h_ne_zero_8)).mp hle'
  rw [hs]
  exact (b.1.map_sub _ _).trans (max_le ((hcol _ hmN).trans_le key) key)

end bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform
