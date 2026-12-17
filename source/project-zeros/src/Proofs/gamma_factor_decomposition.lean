module

public import Proofs.positive_type_character
public import Proofs.character_spectrum_bounds
public import Proofs.galois_fixed_field_character
public import Proofs.prime_ideal_norm_map
public import Proofs.galois_l_function_identity_2
public import Proofs.galois_restriction_fiber
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace spectral_character_approximation.l_function_analytic

open NumberField NumberField.InfinitePlace Complex IntermediateField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem analytic_continuation_right_half_plane_l_function_analytic {Ξ R : ℂ → ℂ} (h_stabilizer_36 : Differentiable ℂ Ξ)
    (hR : DifferentiableOn ℂ R {s : ℂ | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → Ξ s = R s) :
    ∀ s : ℂ, 0 < s.re → Ξ s = R s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := h_stabilizer_36.differentiableOn.analyticOnNhd hU
  have hB := hR.analyticOnNhd hU
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have h2 : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have homogeneous_form_eval_diophantine_approximation_main_2 : Ξ =ᶠ[nhds (2:ℂ)] R := by
    filter_upwards [hO.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs using h s hs
  intro s hs
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv h2 homogeneous_form_eval_diophantine_approximation_main_2 hs

theorem differentiable_gamma_product (F : ℂ → ℂ) (hF : Differentiable ℂ F) (e a b : ℕ) :
    DifferentiableOn ℂ (fun s => s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
      {s : ℂ | 0 < s.re} := by
  have hG : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := by
    intro z hz
    have h : DifferentiableAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z :=
      (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    simpa only [inv_inv] using h
  intro s hs
  have hs' : 0 < s.re := hs
  have h1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have wronskian_valuation_bounds_2 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s :=
    (hG _ h1).comp s (differentiableAt_id.add_const 1)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_id.pow e).mul ((hG s hs').pow a)).mul (wronskian_valuation_bounds_2.pow b)).mul (hF s)

theorem gamma_factor_decomposition (hH : Hecke_functional_equation_and_growth) (hR : Artin_from_Hecke) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (factorization_eq_2 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_triviality_indicator ψ * Complex.exp (L_function_series (induced_character H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ a b : ℕ, (a : ℂ) = (induced_character H ψ 1 + induced_character H ψ τ) / 2 ∧
      (b : ℂ) = (induced_character H ψ 1 - induced_character H ψ τ) / 2 ∧
      ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 0 < s.re →
        Ξ s = s ^ character_triviality_indicator ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s := by
  classical
  obtain ⟨c, hermitian_matrix_eq, hcR⟩ := hR (fixedField H) M (galois_l_function.euler_product_convergence.character_lift_via_gal_equiv H ψ)
  have hind : induced_character H ψ =
      induced_character (decomposition_subgroup (fixedField H) M) (restrict_character_to_decomposition (galois_l_function.euler_product_convergence.character_lift_via_gal_equiv H ψ)) := by
    rw [galois_l_function.euler_product_convergence.character_equality_via_galois]
    rfl
  obtain ⟨ha, hb⟩ := galois_l_function.count_real_complex_places_via_characters (galois_l_function.euler_product_convergence.character_lift_via_gal_equiv H ψ) c hcR φ τ hτ
  refine ⟨nrRealPlaces (fixedField H) - c.real_infinite_places.card + nrComplexPlaces (fixedField H),
    c.real_infinite_places.card + nrComplexPlaces (fixedField H), by rw [hind]; exact ha,
    by rw [hind]; exact hb, ?_⟩
  have h_norm_bound_10 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_triviality_indicator ψ * c.LSeries_2 s := by
    intro s hs
    rw [factorization_eq_2 s hs, galois_l_function.euler_product_convergence.character_equality_via_galois,
      galois_l_function.artin_l_function_galois_invariance (K := fixedField H) (fun g => (galois_l_function.euler_product_convergence.character_lift_via_gal_equiv H ψ g : ℂ)) hs,
      galois_l_function.galois_l_function_identity (galois_l_function.euler_product_convergence.character_lift_via_gal_equiv H ψ) c hermitian_matrix_eq hs]
  have hG : ∀ s : ℂ, c.GammaFactors s =
      Gammaℝ s ^ (nrRealPlaces (fixedField H) - c.real_infinite_places.card + nrComplexPlaces (fixedField H)) *
        Gammaℝ (s + 1) ^ (c.real_infinite_places.card + nrComplexPlaces (fixedField H)) := by
    intro s
    unfold HeckeCharacter.GammaFactors
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
    ring
  obtain ⟨⟨ξ, h_diff_at, xi_comp_inl_eq, xi_ne_zero⟩, -⟩ := hH (fixedField H) c
  refine ⟨if ψ = 1 then ξ else dslope (dslope ξ 0) 1, ?_, ?_⟩
  · split_ifs
    · exact h_diff_at
    · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
        Filter.univ_mem).mpr h_diff_at.differentiableOn
      have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
        Filter.univ_mem).mpr h0
      exact differentiableOn_univ.mp h1
  · refine analytic_continuation_right_half_plane_l_function_analytic ?_ (differentiable_gamma_product F hF _ _ _) ?_
    · split_ifs
      · exact h_diff_at
      · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
          Filter.univ_mem).mpr h_diff_at.differentiableOn
        have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
          Filter.univ_mem).mpr h0
        exact differentiableOn_univ.mp h1
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs; linarith
    have h_s1_ne_zero : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hψ : ψ = 1
    · have he : character_triviality_indicator ψ = 1 := by simp [character_triviality_indicator, hψ]
      rw [if_pos hψ, xi_comp_inl_eq s hs, h_norm_bound_10 s hs, hG s, he]
      ring
    · have he : character_triviality_indicator ψ = 0 := by simp [character_triviality_indicator, hψ]
      have hψ' : galois_l_function.euler_product_convergence.character_lift_via_gal_equiv H ψ ≠ 1 := by
        intro h'
        apply hψ
        refine MonoidHom.ext fun x => ?_
        have := DFunLike.congr_fun h' ((galois_l_function.euler_product_convergence.gal_fixed_field_equiv H).symm x)
        simpa [galois_l_function.euler_product_convergence.character_lift_via_gal_equiv] using this
      have hP : ¬ c.is_trivial := fun   hP => hψ' (hecke_character_trivial_under_conditions _ c hermitian_matrix_eq hP)
      obtain ⟨h_val_bound_5, h_exists_pair⟩ := xi_ne_zero hP
      rw [if_neg hψ, dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ one_ne_zero,
        slope_def_field, slope_def_field, h_val_bound_5, h_exists_pair, xi_comp_inl_eq s hs, h_norm_bound_10 s hs, hG s, he]
      field_simp
      ring

end spectral_character_approximation.l_function_analytic
