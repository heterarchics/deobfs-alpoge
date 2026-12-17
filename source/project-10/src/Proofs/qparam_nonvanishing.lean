module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane

private lemma qparam_eq_implies_integer_shift {z w : ℂ}
    (h : Function.Periodic.qParam 1 z = Function.Periodic.qParam 1 w) : ∃ n : ℤ, z = w + n := by
  unfold Function.Periodic.qParam at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have key : 2 * π * Complex.I * z = 2 * π * Complex.I * (w + n) := by
    simp only [Complex.ofReal_one, div_one] at hn
    linear_combination hn
  exact mul_left_cancel₀ hπ key

theorem qparam_zero_set_countable {B : Polynomial ℂ} (hB : B ≠ 0) :
    {σ : ℍ | B.eval (Function.Periodic.qParam 1 σ) = 0}.Countable := by
  have hfin := Polynomial.finite_setOfPred_isRoot hB
  have hsub : {z : ℂ | B.eval (Function.Periodic.qParam 1 z) = 0} ⊆
      ⋃ ρ ∈ {x | B.IsRoot x}, Function.Periodic.qParam 1 ⁻¹' {ρ} := fun z hz =>
    Set.mem_biUnion (x := Function.Periodic.qParam 1 z) hz (Set.mem_singleton _)
  have hT : {z : ℂ | B.eval (Function.Periodic.qParam 1 z) = 0}.Countable := by
    refine Set.Countable.mono hsub (hfin.countable.biUnion fun ρ _ => ?_)
    rcases (Function.Periodic.qParam 1 ⁻¹' {ρ}).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact he ▸ Set.countable_empty
    · refine (Set.countable_range fun n : ℤ => w + n).mono fun z hz => ?_
      obtain ⟨n, hn⟩ := qparam_eq_implies_integer_shift
        ((Set.mem_singleton_iff.mp hz).trans (Set.mem_singleton_iff.mp hw).symm)
      exact ⟨n, hn.symm⟩
  exact hT.preimage UpperHalfPlane.coe_injective

theorem exists_horizontally_nonvanishing_strip (M : ℕ) (hM : 1 ≤ M) (B : Polynomial ℂ) (hB : B.eval 0 = 1) :
    ∃ Y : ℝ, 1 / (8 * (M : ℝ) ^ 2) ≤ Y ∧ Y ≤ 1 / (4 * (M : ℝ) ^ 2) ∧
      ∀ τ : ℍ, τ.im = Y → B.eval (Function.Periodic.qParam 1 τ) ≠ 0 ∧
        B.eval (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ)) ≠ 0 := by
  have hB0 : B ≠ 0 := by
    rintro rfl
    simp at hB
  have hS := qparam_zero_set_countable hB0
  have ht_result := (hS.image UpperHalfPlane.im).union
    ((hS.preimage (MulAction.injective (lower_unipotent_matrix_valuation_height_bounds_5_3 M))).image UpperHalfPlane.im)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlt : 1 / (8 * (M : ℝ) ^ 2) < 1 / (4 * (M : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt <;> nlinarith
  obtain ⟨Y, hY, h_sdiff_witness⟩ := Set.sdiff_nonempty.mpr fun h =>
    (not_le.mpr hlt) (Cardinal.Real.Icc_countable_iff.mp (ht_result.mono h))
  exact ⟨Y, hY.1, hY.2, fun τ hτ =>
    ⟨fun h => h_sdiff_witness (Or.inl ⟨τ, h, hτ⟩), fun h => h_sdiff_witness (Or.inr ⟨τ, h, hτ⟩)⟩⟩

end valuation_height_bounds_4
