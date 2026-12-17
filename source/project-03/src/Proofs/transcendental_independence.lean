module
public import Proofs.degree6_transcendental

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial valuation_height_bounds_3.heights_valuations_kahler

private theorem linear_independent_transcendental_mul {k K : Type} [Field k] [Field K] [Algebra k K] {t s : K}
    (ht : Transcendental k t) (hs : s ≠ 0) : LinearIndependent k ![s, t * s] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have hp : aeval t (C a + C b * X) = 0 := by
    have : (algebraMap k K a + algebraMap k K b * t) * s = 0 := by
      simp only [Algebra.smul_def] at h
      linear_combination h
    simpa [hs] using this
  have h0 : C a + C b * X = 0 := by
    by_contra kernel_nonzero
    exact ht ⟨_, kernel_nonzero, hp⟩
  exact ⟨by simpa using congr_arg (coeff · 0) h0, by simpa using congr_arg (coeff · 1) h0⟩

theorem main_implication_chain_result_quadratic_field_height_bounds : main_implication_chain_quadratic_field_height_bounds_2 := by
  intro h_main_bound_3 h_deformation hconst h_bound_90 k K _ _ _ _ f t y hf total_coeff_degree infimum_related_value
  have h_separation_3 : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K := hconst k K f t y hf (by omega) infimum_related_value
  have hy2 : y ^ 2 = aeval t f := by
    have := infimum_related_value.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have hy : y ≠ 0 := by
    rintro rfl
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      simp at total_coeff_degree
    exact infimum_related_value.transcendental ⟨f, rational_in_zmultiples_implies_zero, by rw [← hy2]; ring⟩
  obtain ⟨hr₁, hr₂⟩ := h_bound_90 k K f t y hf total_coeff_degree hy2 hy
  obtain ⟨𝓑, rfl, -⟩ := h_main_bound_3 k K h_separation_3 t infimum_related_value.transcendental
  obtain ⟨-, hsub, -, -, hbij⟩ := h_deformation k K 𝓑
  let L : K →ₗ[k] Ω[K⁄k] :=
    (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K 𝓑.t)).restrictScalars k
  have hle : intermediate_submodule_field_extension_valuation k K ≤ (Submodule.span k (Set.range 𝓑.s)).map L := by
    intro ω hω
    obtain ⟨s, rfl⟩ := hbij.2 ω
    exact ⟨s, hsub s hω, rfl⟩
  have := FiniteDimensional.span_of_finite k (Set.finite_range 𝓑.s)
  have : FiniteDimensional k (intermediate_submodule_field_extension_valuation k K) := Submodule.finiteDimensional_of_le hle
  let v : Fin 2 → intermediate_submodule_field_extension_valuation k K := ![⟨_, hr₁⟩, ⟨_, hr₂⟩]
  have boolean_component_weight : LinearIndependent k v := by
    refine LinearIndependent.of_comp (intermediate_submodule_field_extension_valuation k K).subtype ?_
    convert (linear_independent_transcendental_mul infimum_related_value.transcendental (inv_ne_zero hy)).map' L
      (LinearMap.ker_eq_bot.2 hbij.1) using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨h_separation_3, by simpa [genus_2] using boolean_component_weight.fintype_card_le_finrank⟩

end valuation_height_bounds_3.quadratic_field_height_bounds
