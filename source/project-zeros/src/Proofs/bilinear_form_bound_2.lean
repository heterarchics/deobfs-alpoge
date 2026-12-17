module

public import Proofs.group_convolution_negativity
public import Proofs.analytic_order_cocycle
public import Proofs.mobius_exponential_integral

@[expose] public section

namespace spectral_character_approximation.group_convolution_negativity

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem norm_of_opaque_bilinear_form_bound (θ e : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖group_convolution_form θ e‖ ≤ (∑ σ : G, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  have h := convolution_perturbation_bound θ 0 e (a := 0) (fun τ => by simp) hb
  have hz : group_convolution_form θ 0 = 0 := by simp [group_convolution_form]
  simpa [hz] using h

theorem real_part_perturbation_bound (θ A e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖A τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (group_convolution_form θ (fun τ => A τ + e τ)).re ≤
      (group_convolution_form θ A).re + (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := convolution_perturbation_bound θ A e ha hb
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (group_convolution_form θ (fun τ => A τ + e τ) - group_convolution_form θ A))
  rw [Complex.sub_re] at h2
  linarith

theorem existence_of_negative_quadratic_bound (D : analytic_input_data sh) (h0 : ∑ σ : G, D.average_gap 0 σ = 0) {γ : ℝ}
    (hγ : ¬ positive_definite (D.average_gap γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ u0 T : ℝ, 0 < u0 → 0 ≤ T →
      ∑ t ∈ ({0, γ, -γ} : Finset ℝ),
          (group_convolution_form (D.average_gap t) (fun τ => complex_exponential_integral T (target γ ψ u0 T τ) t)).re ≤
        -(κ * logarithmic_main_term u0 T ^ 2) + C * (logarithmic_main_term u0 T + 1) := by
  rcases eq_or_ne γ 0 with rfl | h_diag_bound
  · have hθ : ∀ σ, starRingEnd ℂ (D.average_gap 0 σ) = D.average_gap 0 σ := fun σ => by
      have := cocycle_negation_conjugation D 0 σ
      rw [neg_zero] at this
      exact this.symm
    obtain ⟨x, hx1, hx⟩ := real_valued_negativity_witness hθ hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa [Complex.norm_real] using hx1 τ,
      -(group_convolution_form (D.average_gap 0) (fun τ => (x τ : ℂ))).re, by linarith, 0, fun u0 T hu0 hT => ?_⟩
    have hS : ({0, 0, -0} : Finset ℝ) = {0} := by simp
    rw [hS, Finset.sum_singleton]
    have hF : (fun τ => complex_exponential_integral T (target 0 (fun τ => (x τ : ℂ)) u0 T τ) 0) =
        fun τ => (logarithmic_main_term u0 T : ℂ) + ((logarithmic_main_term u0 T : ℝ) : ℂ) * (x τ : ℂ) := by
      funext τ
      rw [target_decomposition _ _ hu0 hT]
      simp only [add_zero, sub_zero, at_zero_eq_integral hu0 hT, Complex.conj_ofReal]
      ring
    rw [hF, convolution_shift_invariance_group_convolution_negativity _ _ h0, convolution_scalar_linearity, Complex.re_ofReal_mul]
    nlinarith
  · obtain ⟨φ, hφ1, hφ⟩ := negativity_witness_exists hγ
    have hg : 0 < |γ| := abs_pos.2 h_diag_bound
    set n : ℝ := (Fintype.card G : ℝ) with hn
    set S0 : ℝ := ∑ σ : G, ‖D.average_gap 0 σ‖ with hS0
    set S1 : ℝ := ∑ σ : G, ‖D.average_gap γ σ‖ with hS1
    set kth_power_subalgebra_galois_action : ℝ := ∑ σ : G, ‖D.average_gap (-γ) σ‖ with hS2
    set b : ℝ := 3 / |γ| with hb
    set index_three : ℝ := 2 / |γ| with corollary_Q
    have quadratic_form_real_part_nonnegativity : 0 ≤ n := Nat.cast_nonneg _
    have h_exists_polynomial : 0 ≤ S0 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_s_ge_ten : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have s_pow_20_pos : 0 ≤ kth_power_subalgebra_galois_action := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_b_nonneg : 0 ≤ b := by positivity
    have h_coeff_zero_ne : 0 ≤ index_three := by positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ1 τ,
      -(group_convolution_form (D.average_gap γ) φ).re / 2, by linarith, S0 * (n * index_three ^ 2) + (S1 + kth_power_subalgebra_galois_action) * (n * (b + b ^ 2)),
      fun u0 T hu0 hT => ?_⟩
    set B : ℝ := logarithmic_main_term u0 T with hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (norm_le_integral hu0 hT 0)
    have b_is_homogeneous : ∀ ξ : ℝ, ξ ≠ 0 → ‖mobius_composed_complex_exponential_integral u0 T ξ‖ ≤ 2 / |ξ| := fun ξ hξ =>
      norm_le_two_over_abs hu0 hT hξ
    have half_r_s_eq : ∀ (τ : G) (ξ : ℝ), ξ ≠ 0 →
        ‖starRingEnd ℂ (φ τ) / 2 * mobius_composed_complex_exponential_integral u0 T ξ‖ ≤ 1 / |ξ| ∧
          ‖φ τ / 2 * mobius_composed_complex_exponential_integral u0 T ξ‖ ≤ 1 / |ξ| := by
      intro τ ξ hξ
      have h1 := b_is_homogeneous ξ hξ
      have h2 := hφ1 τ
      have neg_varpi_le_xi : 0 < |ξ| := abs_pos.2 hξ
      have key : ‖φ τ‖ / 2 * ‖mobius_composed_complex_exponential_integral u0 T ξ‖ ≤ 1 / |ξ| := by
        calc ‖φ τ‖ / 2 * ‖mobius_composed_complex_exponential_integral u0 T ξ‖ ≤ 1 / 2 * (2 / |ξ|) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / |ξ| := by ring
      refine ⟨?_, ?_⟩ <;> simpa [norm_mul, Complex.norm_conj] using key
    have abs_sum_eq : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have h_abs_diff : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    have h_j_bound_2 : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      rw [hb, div_add_div _ _ hg.ne' (by positivity), div_le_div_iff₀ (by positivity) hg]
      nlinarith
    have hne1 : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h_diag_bound h.symm, fun h => h_diag_bound (by linarith)⟩
    have hne2 : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact h_diag_bound (by linarith)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have e0 : (group_convolution_form (D.average_gap 0) (fun τ => complex_exponential_integral T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0)).re ≤ S0 * (n * index_three ^ 2) := by
      have hF : (fun τ => complex_exponential_integral T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0) =
          fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * mobius_composed_complex_exponential_integral u0 T γ +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * mobius_composed_complex_exponential_integral u0 T (-γ)) := by
        funext τ
        rw [target_decomposition _ _ hu0 hT, at_zero_eq_integral hu0 hT, zero_add, zero_sub]
        ring
      rw [hF, convolution_shift_invariance_group_convolution_negativity _ _ h0]
      refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_of_opaque_bilinear_form_bound _ _ ?_)
      intro τ
      rw [Complex.conj_conj]
      refine (norm_add_le _ _).trans ?_
      have h1 := (half_r_s_eq τ γ h_diag_bound).1
      have h2 := (half_r_s_eq τ (-γ) (neg_ne_zero.2 h_diag_bound)).2
      rw [abs_neg] at h2
      rw [corollary_Q]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have e1 : (group_convolution_form (D.average_gap γ) (fun τ => complex_exponential_integral T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ)).re ≤
        (B / 2) ^ 2 * (group_convolution_form (D.average_gap γ) φ).re + S1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => complex_exponential_integral T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ) =
          fun τ => ((B / 2 : ℝ) : ℂ) * φ τ + (mobius_composed_complex_exponential_integral u0 T γ +
            starRingEnd ℂ (φ τ) / 2 * mobius_composed_complex_exponential_integral u0 T (γ + γ)) := by
        funext τ
        rw [target_decomposition _ _ hu0 hT, sub_self, at_zero_eq_integral hu0 hT, Complex.conj_conj]
        push_cast
        ring
      rw [hF]
      refine (real_part_perturbation_bound _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := b_is_homogeneous γ h_diag_bound
        have h2 := (half_r_s_eq τ (γ + γ) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero h_diag_bound)).1
        rw [abs_sum_eq] at h2
        linarith
      · rw [convolution_scalar_linearity, Complex.re_ofReal_mul]
    have e2 : (group_convolution_form (D.average_gap (-γ)) (fun τ => complex_exponential_integral T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ))).re ≤
        (B / 2) ^ 2 * (group_convolution_form (D.average_gap γ) φ).re + kth_power_subalgebra_galois_action * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => complex_exponential_integral T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ)) =
          fun τ => ((B / 2 : ℝ) : ℂ) * starRingEnd ℂ (φ τ) + (mobius_composed_complex_exponential_integral u0 T (-γ) +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * mobius_composed_complex_exponential_integral u0 T (-γ - γ)) := by
        funext τ
        rw [target_decomposition _ _ hu0 hT, neg_add_cancel, at_zero_eq_integral hu0 hT]
        push_cast
        ring
      rw [hF]
      refine (real_part_perturbation_bound _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_conj]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := b_is_homogeneous (-γ) (neg_ne_zero.2 h_diag_bound)
        rw [abs_neg] at h1
        have h2 := (half_r_s_eq τ (-γ - γ) (by
          rw [show -γ - γ = -(2 * γ) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h_diag_bound))).2
        rw [Complex.conj_conj] at *
        rw [h_abs_diff] at h2
        linarith
      · have hθ : D.average_gap (-γ) = fun σ => starRingEnd ℂ (D.average_gap γ σ) := funext (cocycle_negation_conjugation D γ)
        have hc : (group_convolution_form (D.average_gap (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re =
            (group_convolution_form (D.average_gap γ) φ).re := by
          rw [hθ, convolution_conjugate, Complex.conj_re]
        rw [convolution_scalar_linearity, Complex.re_ofReal_mul, hc]
    have h_extra_bound_3 : 0 ≤ B * b := mul_nonneg hB0 h_b_nonneg
    have t1 : 0 ≤ S0 * (n * index_three ^ 2) * B := by positivity
    have t2 : 0 ≤ (S1 + kth_power_subalgebra_galois_action) * (n * (b + b ^ 2 * B)) := by positivity
    nlinarith

end spectral_character_approximation.group_convolution_negativity
