module

public import Proofs.artin_l_function_series
public import Proofs.galois_spectrum_summability
public import Proofs.frobenius_inertia_membership
public import Proofs.galois_sum_formula
public import Proofs.euler_factor_nonvanishing
public import Proofs.prime_norm_transfer
public import Proofs.galois_fixed_field_character
public import Proofs.height_one_ideal_norm
public import Proofs.frobenius_density_summability
public import Proofs.frobenius_density_invariant

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain

open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace euler_product_convergence

theorem height_one_spectrum_has_sum (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        averaged_galois_character_sum (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * dedekind_zeta_series σ s) := by
  set F : ℕ × ℕ → ℂ := fun pj => ∑ σ, φ σ * dirichlet_series_prime_term (additive_combinatorics_sieve.arith_frob_density M) σ s pj with h_theta_zero_linear
  have hF : HasSum F (∑ σ, φ σ * dedekind_zeta_series σ s) :=
    hasSum_sum fun σ _ => (euler_product_summable σ hs).hasSum.mul_left (φ σ)
  set e : HeightOneSpectrum (𝓞 ℚ) × ℕ → ℕ × ℕ :=
    fun vj => (Ideal.absNorm vj.1.asIdeal, vj.2 + 1) with euler_eval_def
  have he : Function.Injective e := by
    rintro ⟨v, j⟩ ⟨w, k⟩ h
    simp only [euler_eval_def, Prod.mk.injEq] at h
    exact Prod.ext (height_one_abs_norm_injective_euler_product_convergence h.1) (by simpa using h.2)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x ∉ Set.range e, F x = 0 := by
    rintro ⟨p, j⟩ hx
    have hnot : ¬ (p.Prime ∧ 1 ≤ j) := by
      rintro ⟨hp, hj⟩
      obtain ⟨v, boolean_component_weight⟩ := height_one_abs_norm_surjective hp
      exact hx ⟨(v, j - 1), Prod.ext boolean_component_weight (by simp only [euler_eval_def]; omega)⟩
    simp only [h_theta_zero_linear, dirichlet_series_prime_term, hnot, if_false, mul_zero, Finset.sum_const_zero]
  have h2 := (he.hasSum_iff house_zero_eq_zero_house_function_and_theta_polynomials).mpr hF
  convert h2 using 1
  funext ⟨v, j⟩
  have hp := height_one_ideal_abs_norm_prime v
  simp only [Function.comp, h_theta_zero_linear, euler_eval_def, dirichlet_series_prime_term, hp, true_and, le_add_iff_nonneg_left,
    zero_le, if_true]
  push_cast
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M
  · simp [hd, additive_combinatorics_sieve.arith_frob_density]
  · rw [if_pos hd, ← galois_sum_formula φ v hd (j + 1) (by omega), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem exists_E_function_with_log_deriv (hR : Artin_from_Hecke) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          averaged_galois_character_sum (K := ℚ) (induced_character H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨c, hc, -⟩ := hR (IntermediateField.fixedField H) M (character_lift_via_gal_equiv H ψ)
  have hrc : is_arith_frob_condition (character_lift_via_gal_equiv H ψ) c := hc
  set B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M} with b_def
  have hB : B.Finite := height_one_primes_dividing_discr_finite M
  set T := (finite_fibers_under_comap (K := IntermediateField.fixedField H) hB).toFinset with hT
  have hN : ∀ w ∈ T, 2 ≤ Ideal.absNorm w.asIdeal := fun w _ => height_one_norm_bound w
  have ha : ∀ w ∈ T, ‖c.toFun w.asIdeal‖ ≤ 1 := fun w _ => c.norm_le_one _
  set E₀ := dirichlet_series_euler_factor T (fun w => Ideal.absNorm w.asIdeal) (fun w => c.toFun w.asIdeal) with h_disjoint_surj_4
  refine ⟨E₀, euler_factor_differentiable _ _ _ hN, fun s hs => euler_factor_nonvanishing _ _ _ hN ha hs,
    dirichlet_series_bounded_on_right_half_plane _ _ _ hN ha, dirichlet_series_lower_bound _ _ _ hN ha, fun s hs => ?_⟩
  have h1 := dirichlet_series_log_derivative_has_sum T (fun w => Ideal.absNorm w.asIdeal)
    (fun w => c.toFun w.asIdeal) hN ha (s := s) (by linarith)
  rw [character_equality_via_galois H ψ]
  convert galois_hassum_transfer (fun g => (character_lift_via_gal_equiv H ψ g : ℂ)) B (s := s)
    (t := deriv E₀ s / E₀ s) ?_ using 1
  · funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
    · have h' : vj.1 ∈ B := h
      rw [if_pos h, if_pos h']
    · have h' : vj.1 ∉ B := h
      rw [if_neg h, if_neg h']
  have hinj : Function.Injective
      (fun composed_polynomial_evaluation : T × ℕ => ((composed_polynomial_evaluation.1 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))), composed_polynomial_evaluation.2)) := by
    rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨w', hw'⟩, j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨w, j⟩ hx
    rw [if_neg]
    intro hw
    exact hx ⟨(⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩, j), rfl⟩
  · convert h1 using 1
    funext ⟨⟨w, hw⟩, j⟩
    have hw' : ∃ v ∈ B, Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (IntermediateField.fixedField H)))
        w.asIdeal = v.asIdeal := by
      have hw₁ := hw
      rw [hT, Set.Finite.mem_toFinset] at hw₁
      exact hw₁
    simp only [Function.comp]
    rw [if_pos hw', frobenius_sum_equals_character_power _ c hrc w (j + 1) (by omega)]

end euler_product_convergence

open euler_product_convergence in
theorem log_deriv_decomposition_with_E (hR : Artin_from_Hecke) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, induced_character H ψ σ * dedekind_zeta_series σ s =
        -deriv (L_function_series (induced_character H ψ)) s - deriv E s / E s := by
  obtain ⟨E, hE, h_e_eq_zero, h_sum_elim_comp, h_applied_2, h_trans_3⟩ := exists_E_function_with_log_deriv hR H ψ
  refine ⟨E, hE, h_e_eq_zero, h_sum_elim_comp, h_applied_2, fun s hs => ?_⟩
  have hsum := (height_one_spectrum_has_sum (induced_character H ψ) hs).add (h_trans_3 s hs)
  have term_dcreeo : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      averaged_galois_character_sum (K := ℚ) (induced_character H ψ) vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      (∑ σ, induced_character H ψ σ * dedekind_zeta_series σ s + deriv E s / E s) := by
    convert hsum using 1
    funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [h]
  rw [(full_series_has_deriv_at (induced_character H ψ) hs).deriv, term_dcreeo.tsum_eq]
  ring

theorem conjugation_invariant (σ τ : Gal(M/ℚ)) (s : ℂ) :
    dedekind_zeta_series (τ * σ * τ⁻¹) s = dedekind_zeta_series σ s := by
  unfold dedekind_zeta_series
  congr 1
  funext pj
  unfold dirichlet_series_prime_term
  split_ifs with h
  · congr 3
    refine Finset.sum_bij' (fun c _ => τ⁻¹ * c * τ) (fun c _ => τ * c * τ⁻¹)
      (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by group) (fun c _ => by group)
      (fun c _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have house_pow_le_pow_house : (τ⁻¹ * c * τ) ^ pj.2 = τ⁻¹ * c ^ pj.2 * τ := by
        simpa using conj_pow (a := τ⁻¹) (b := c) (i := pj.2)
      rw [house_pow_le_pow_house, hc]
      group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [conj_pow, hc]
    · rw [← euler_product_convergence.frobenius_density_conjugation_invariant (τ⁻¹ * c * τ) τ]
      congr 1
      group
  · rfl

end spectral_character_approximation.galois_l_function
