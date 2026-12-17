import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma differentiable_inverse_of_function (c : HeckeCharacter K) :
    Differentiable ℂ (fun s => (c.GammaFactors s)⁻¹) := by
  have h_sum_elim_eq : (fun s => (c.GammaFactors s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.real_infinite_places.card) * (Gammaℝ (s + 1))⁻¹ ^ c.real_infinite_places.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [HeckeCharacter.GammaFactors, mul_inv, inv_pow]
  rw [h_sum_elim_eq]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

private lemma nonvanishing_on_right_half_plane (c : HeckeCharacter K) (s : ℂ)
    (hs : 0 < s.re) : c.GammaFactors s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold HeckeCharacter.GammaFactors
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

open scoped Classical in
theorem existence_differentiable_factorization (hhk : Hecke_functional_equation_and_growth) (c : HeckeCharacter K) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = (if c.is_trivial then s - 1 else 1) * c.LSeries_2 s := by
  obtain ⟨⟨ξ, h_diff_at, hξ, h_witness_16⟩, ⟨f₀, f_zero_prop, h_f_bound, -⟩⟩ := hhk K c
  by_cases hc : c.is_trivial
  · refine ⟨f₀, f_zero_prop, fun s hs => ?_⟩
    simp only [hc, ↓reduceIte]
    exact h_f_bound s hs
  · obtain ⟨h_val_bound_5, xi_ne_zero⟩ := h_witness_16 hc
    set g : ℂ → ℂ := fun s => (c.GammaFactors s)⁻¹ with def_g_def
    have hgd : Differentiable ℂ g := differentiable_inverse_of_function c
    set h : ℂ → ℂ := fun s => ξ s * g s with h_witt_eq
    have h_div_case : Differentiable ℂ h := h_diff_at.mul hgd
    have height_bound_with_discriminant_height_and_lattice_definitions : h 0 = 0 := by simp [h_witt_eq, xi_ne_zero]
    have norm_le_one_2 : h 1 = 0 := by simp [h_witt_eq, h_val_bound_5]
    set u : ℂ → ℂ := dslope h 0 with h_u_exists_2
    have hud : Differentiable ℂ u := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 h_div_case.differentiableOn
    have u_expression : ∀ s, s * u s = h s := by
      intro s
      have := sub_smul_dslope_of_zero height_bound_with_discriminant_height_and_lattice_definitions s
      simpa [smul_eq_mul] using this
    have hu1 : u 1 = 0 := by
      rw [h_u_exists_2, dslope_of_ne _ one_ne_zero, slope_def_field, norm_le_one_2, height_bound_with_discriminant_height_and_lattice_definitions]
      simp
    refine ⟨dslope u 1, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hud.differentiableOn
    · intro s hs
      simp only [hc, ↓reduceIte, one_mul]
      have hΛ : (s - 1) * dslope u 1 s = u s := by
        have := sub_smul_dslope_of_zero hu1 s
        simpa [smul_eq_mul] using this
      have hs0 : s ≠ 0 := by
        intro h0; rw [h0] at hs; simp at hs; linarith
      have hs1 : s - 1 ≠ 0 := by
        intro h1
        have : s = 1 := sub_eq_zero.1 h1
        rw [this] at hs; simp at hs
      have hgf : c.GammaFactors s * g s = 1 :=
        mul_inv_cancel₀ (nonvanishing_on_right_half_plane c s (by linarith))
      have key : s * (s - 1) * dslope u 1 s = s * (s - 1) * c.LSeries_2 s := by
        calc s * (s - 1) * dslope u 1 s = s * u s := by rw [← hΛ]; ring
          _ = h s := u_expression s
          _ = ξ s * g s := rfl
          _ = s * (s - 1) * c.LSeries_2 s * (c.GammaFactors     s * g s) := by rw [hξ s hs]; ring
          _ = s * (s - 1) * c.LSeries_2 s := by rw [hgf, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) key

end

end invariant_function_structure.hecke_characters_and_lseries
