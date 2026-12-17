module

public import Proofs.positive_type_character
public import Proofs.analytic_order_finite_zero
public import Proofs.zeta_log_derivative_2
public import Proofs.galois_spectrum_summability

@[expose] public section

namespace spectral_character_approximation.l_function_analytic

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem l_function_analytic_order_formula (hR : Artin_from_Hecke) (hMI : induced_character_orthogonality) (D : analytic_input_data (additive_combinatorics_sieve.arith_frob_density M)) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (factorization_eq_2 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_triviality_indicator ψ * Complex.exp (L_function_series (induced_character H ψ) s))
    (γ : ℝ) :
    (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, D.average_gap γ g * induced_character H ψ g := by
  classical
  obtain ⟨E, disc_formula, h_e_eq_zero, -, -, q_exists⟩ := galois_l_function.log_deriv_decomposition_with_E hR H ψ
  have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h_sieve_weight_2 : ∑ g, induced_character H ψ g = (Fintype.card Gal(M/ℚ) : ℂ) * (character_triviality_indicator ψ : ℂ) := by
    have h := hMI Gal(M/ℚ) H ψ
    rw [Nat.card_eq_fintype_card] at h
    have he : (character_triviality_indicator ψ : ℂ) = (Fintype.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, induced_character H ψ g := by
      rw [h]
      by_cases hψ : ψ = 1 <;> simp [character_triviality_indicator, hψ]
    rw [he, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set b : D.idx → ℂ := fun k => ∑ σ, induced_character H ψ σ * D.coef σ k with hb
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ (n : ℕ) (u X L' : ℂ), u ≠ 0 → X ≠ 0 →
      ((n : ℂ) * u ^ (n - 1) * 1 * X + u ^ n * (X * L')) / (u ^ n * X) = n / u + L' := by
    intro n u X L' hu hX
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_div]
      field_simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have chosen_property : ∀ s : ℂ, 1 < s.re →
      F s ≠ 0 ∧ deriv F s / F s = (character_triviality_indicator ψ : ℂ) / (s - 1) + deriv (L_function_series (induced_character H ψ)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hL := galois_l_function.full_series_has_deriv_at (induced_character H ψ) hs
    have homogeneous_form_eval_diophantine_approximation_main_2 : F =ᶠ[nhds s] fun t => (t - 1) ^ character_triviality_indicator ψ * Complex.exp (L_function_series (induced_character H ψ) t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun t ht => factorization_eq_2 t ht)
    have h1 : HasDerivAt (fun t : ℂ => (t - 1) ^ character_triviality_indicator ψ)
        ((character_triviality_indicator ψ : ℂ) * (s - 1) ^ (character_triviality_indicator ψ - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).pow (character_triviality_indicator ψ)
    have hG : HasDerivAt (fun t => (t - 1) ^ character_triviality_indicator ψ * Complex.exp (L_function_series (induced_character H ψ) t)) _ s :=
      h1.mul hL.differentiableAt.hasDerivAt.cexp
    have hX : Complex.exp (L_function_series (induced_character H ψ) s) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [factorization_eq_2 s hs]
      exact mul_ne_zero (pow_ne_zero _ hs1) hX
    · rw [homogeneous_form_eval_diophantine_approximation_main_2.deriv_eq, hG.deriv, factorization_eq_2 s hs]
      exact key _ _ _ _ hs1 hX
  have hFE : ∀ s : ℂ, 1 < s.re → deriv (F * E) s / (F * E) s =
      ∑ k, b k * (deriv (D.fn k) s / D.fn k s) + (fun _ => (0 : ℂ)) s := by
    intro s hs
    obtain ⟨hF0, h_exists_f_2⟩ := chosen_property s hs
    have h_split_degree_zero : E s ≠ 0 := h_e_eq_zero s (by linarith)
    have hsplit : deriv (F * E) s / (F * E) s = deriv F s / F s + deriv E s / E s := by
      rw [deriv_mul (hF s) (disc_formula s), Pi.mul_apply]
      field_simp
    have hD : ∀ σ, dedekind_zeta_series σ s = 1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
      fun σ => (D.power_series_sum_definition σ s hs).tsum_eq
    have hsum := q_exists s hs
    simp only [hD] at hsum
    have h1 : ∑ σ, induced_character H ψ σ * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s)) =
        (∑ σ, induced_character H ψ σ) * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) -
          ∑ k, b k * (deriv (D.fn k) s / D.fn k s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, hb]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hc : ((Fintype.card Gal(M/ℚ) : ℂ) * (character_triviality_indicator ψ : ℂ)) *
        (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) = (character_triviality_indicator ψ : ℂ) / (s - 1) := by
      field_simp
    rw [h1, h_sieve_weight_2, hc] at hsum
    rw [hsplit, h_exists_f_2]
    linear_combination hsum
  have hz : (0 : ℝ) < (1 / 2 + γ * Complex.I : ℂ).re := by simp
  have add_order_eq_n := analytic_order_sum_decomposition (F * E) D.fn b (fun _ => 0) (hF.mul disc_formula) D.entire_function_subalgebra
    (differentiableOn_const 0)
    (fun s hs => mul_ne_zero (chosen_property s hs).1 (h_e_eq_zero s (by linarith)))
    (fun k s hs => D.fn_ne_zero k s (by linarith)) hFE _ hz
  have alpha_is_integral : AnalyticAt ℂ E (1 / 2 + γ * Complex.I) := disc_formula.analyticAt _
  have hFa : AnalyticAt ℂ F (1 / 2 + γ * Complex.I) := hF.analyticAt _
  have hmul : analyticOrderNatAt (F * E) (1 / 2 + γ * Complex.I) =
      analyticOrderNatAt F (1 / 2 + γ * Complex.I) := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul hFa alpha_is_integral,
      alpha_is_integral.analyticOrderAt_eq_zero.mpr (h_e_eq_zero _ hz), add_zero]
  rw [← hmul, add_order_eq_n]
  simp only [hb, analytic_input_data.average_gap, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

end spectral_character_approximation.l_function_analytic
