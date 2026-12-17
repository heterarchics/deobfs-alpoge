module

public import Proofs.kahler_differential_nonvanishing

public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

variable {g : ℕ}

private theorem finite_set_nonunit_valuations {L : Type} [Field L] [NumberField L] {c : L}
    (hc : c ≠ 0) : {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (𝓞 L) c⁻¹)).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inr (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc, h⟩)
  · exact Or.inl h

private theorem valuation_eq_one_implies_zero {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {c : L} (h : w.valuation L c = 1) :
    local_height_contribution_gaussian_theta_transformations w w c = 0 := by
  simp [local_height_contribution_gaussian_theta_transformations, valuation_log_gaussian_theta_transformations, h]

theorem main_theorem_statement_gaussian_theta_transformations_3 : bounded_and_nonneg_implies_finite_support (g := g) := by
  intro L K _ _ _ _ m ⟨c, hc, hbound⟩ h_product_bound_2
  refine ((finite_set_nonunit_valuations hc).union (Filter.eventually_cofinite.1 h_product_bound_2)).subset ?_
  intro w hw
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hle := hbound w
  rw [valuation_eq_one_implies_zero h.1, EReal.coe_zero] at hle
  exact hw (le_antisymm hle h.2)

end bounded_height_framework_2.gaussian_theta_transformations
