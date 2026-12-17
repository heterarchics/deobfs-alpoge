module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

private theorem embedding_norm_eq_absNorm_pow (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-valuation_log_at v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [valuation_log_at, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem finite_nonzero_valuation_set (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v boolean_component_weight => ?_
  change ‖FinitePlace.embedding v x‖ ≠ 1
  rw [embedding_norm_eq_absNorm_pow v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
    (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
  exact boolean_component_weight

private theorem special_place_subset_union (j : F) :
    {v : HeightOneSpectrum (𝓞 F) | good_reduction_or_nondivisibility v j} ⊆
      {v | valuation_log_at v j ≠ 0} ∪ {v | valuation_log_at v (j - 1728) ≠ 0} := by
  rintro v (h | h | h)
  · exact Or.inl (ne_of_lt h)
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)
theorem finite_relevant_places_single (M p : ℕ) (j : F) : (height_one_good_set M p j).Finite := by
  refine ((finite_nonzero_valuation_set j).union (finite_nonzero_valuation_set (j - 1728))).subset ?_
  rintro v ⟨-, h | h | h⟩
  · exact Or.inl (ne_of_lt (neg_pos.mp h.1))
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)

theorem height_sum_formula_single (M p : ℕ) (j : F) :
    restricted_height_sum_single_j M p j = (∑ᶠ v ∈ height_one_good_set M p j, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

theorem finite_relevant_places_pair (M p : ℕ) (j₁ j₂ : F) : (height_one_good_set_two_j M p j₁ j₂).Finite := by
  refine (((finite_nonzero_valuation_set j₁).union (finite_nonzero_valuation_set (j₁ - 1728))).union
    ((finite_nonzero_valuation_set j₂).union (finite_nonzero_valuation_set (j₂ - 1728)))).subset ?_
  rintro v ⟨-, -, -, h | h⟩
  · exact Or.inl (special_place_subset_union j₁ h)
  · exact Or.inr (special_place_subset_union j₂ h)

theorem height_sum_formula_pair (M p : ℕ) (j₁ j₂ : F) :
    restricted_height_sum_two_j M p j₁ j₂ =
      (∑ᶠ v ∈ height_one_good_set_two_j M p j₁ j₂, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

end valuation_height_bounds_4
