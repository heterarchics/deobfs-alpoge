import Mathlib
import Proofs.hecke_character_lseries

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

open Complex in
private lemma dirichlet_series_inverse_differentiable {K : Type} [Field K] [NumberField K]
    (c : HeckeCharacter K) : Differentiable ℂ (fun s => (c.GammaFactors s)⁻¹) := by
  have h_sum_elim_eq : (fun s => (c.GammaFactors s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.real_infinite_places.card) * (Gammaℝ (s + 1))⁻¹ ^ c.real_infinite_places.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [HeckeCharacter.GammaFactors, mul_inv, inv_pow]
  rw [h_sum_elim_eq]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

open Complex in
private lemma dirichlet_series_nonvanishing_right_half_plane {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K)
    (s : ℂ) (hs : 0 < s.re) : c.GammaFactors s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold HeckeCharacter.GammaFactors
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem dirichlet_series_bounded_on_strip (hH : Hecke_functional_equation_and_growth) {K : Type} [Field K]
    [NumberField K] (c : HeckeCharacter K) (hc : ¬ c.is_trivial) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ‖c.LSeries_2 s‖ ≤ B := by
  obtain ⟨⟨ξ, h_diff_at_2, hξ, h_witness_25⟩, -⟩ := hH K c
  obtain ⟨h_val_bound_7, -⟩ := h_witness_25 hc
  set g : ℂ → ℂ := fun s => (c.GammaFactors s)⁻¹ with def_g_def
  have hgd : Differentiable ℂ g := dirichlet_series_inverse_differentiable c
  set h : ℂ → ℂ := fun s => ξ s * g s with h_witt_eq
  have h_div_case : Differentiable ℂ h := h_diff_at_2.mul hgd
  have norm_le_one_2 : h 1 = 0 := by simp [h_witt_eq, h_val_bound_7]
  set u : ℂ → ℂ := dslope h 1 with h_u_exists_2
  have hud : Differentiable ℂ u := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 h_div_case.differentiableOn
  have u_expression : ∀ s, (s - 1) * u s = h s := by
    intro s
    have := sub_smul_dslope_of_zero norm_le_one_2 s
    simpa [smul_eq_mul] using this
  have hL : ∀ s : ℂ, 1 < s.re → s * c.LSeries_2 s = u s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h1
      have : s = 1 := sub_eq_zero.1 h1
      rw [this] at hs; simp at hs
    have hgf : c.GammaFactors s * g s = 1 :=
      mul_inv_cancel₀ (dirichlet_series_nonvanishing_right_half_plane c s (by linarith))
    have key : (s - 1) * (s * c.LSeries_2 s) = (s - 1) * u s := by
      calc (s - 1) * (s * c.LSeries_2 s)
          = s * (s - 1) * c.LSeries_2 s * (c.GammaFactors s * g s) := by rw [hgf]; ring
        _ = ξ s * g s := by rw [hξ s hs]; ring
        _ = (s - 1) * u s := (u_expression s).symm
    exact mul_left_cancel₀ hs1 key
  have hcont : ContinuousOn (fun t : ℝ => u (t : ℂ)) (Set.Icc 1 2) :=
    (hud.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 pfaffian_as_determinant_of_submatrix => ?_⟩
  have hasFDeriv_re_of_hasDerivAt : 1 < (s : ℂ).re := by simpa using hs1
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.le, pfaffian_as_determinant_of_submatrix⟩
  have hb : ‖u (s : ℂ)‖ ≤ C := hC s hmem
  have heq := hL s hasFDeriv_re_of_hasDerivAt
  have hnorm : ‖(s : ℂ)‖ * ‖c.LSeries_2 s‖ = ‖u (s : ℂ)‖ := by
    rw [← norm_mul, heq]
  have norm_eq_self : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [norm_eq_self] at hnorm
  have h0 : 0 ≤ ‖c.LSeries_2 s‖ := norm_nonneg _
  nlinarith

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
