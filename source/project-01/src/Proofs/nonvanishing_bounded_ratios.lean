module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem nonvanishing_implies_bounded_ratios_assertion : nonvanishing_implies_bounded_ratios := by
  intro kernel_nonzero g M hM τ hτ L _ i F _ _ ρ hρ O
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun c => O.valuation (normalized_evaluation hM ρ c)) ⟨zero_cocycle hM, Finset.mem_univ _⟩
  refine ⟨b, fun c => ?_⟩
  have h0 : normalized_evaluation hM ρ b ≠ 0 := kernel_nonzero g M hM τ hτ L i F ρ hρ b
  have hpos : 0 < O.valuation (normalized_evaluation hM ρ b) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb c (Finset.mem_univ c)

end bounded_height_framework_2.gaussian_theta_transformations
