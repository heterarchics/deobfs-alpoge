module

public import Proofs.prime_sum_integral
public import Proofs.induced_character_orthogonality_2

@[expose] public section

namespace spectral_character_approximation.group_convolution_negativity

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def group_convolution_form (θ φ : G → ℂ) : ℂ :=
  ∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)

theorem convolution_scalar_linearity (θ φ : G → ℂ) (c : ℝ) :
    group_convolution_form θ (fun τ => (c : ℂ) * φ τ) = ((c ^ 2 : ℝ) : ℂ) * group_convolution_form θ φ := by
  simp only [group_convolution_form, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  push_cast
  ring

theorem convolution_conjugate (θ φ : G → ℂ) :
    group_convolution_form (fun σ => starRingEnd ℂ (θ σ)) (fun τ => starRingEnd ℂ (φ τ)) =
      starRingEnd ℂ (group_convolution_form θ φ) := by
  simp only [group_convolution_form, map_sum, map_mul, Complex.conj_conj]

theorem convolution_shift_invariance_group_convolution_negativity (θ e : G → ℂ) (h0 : ∑ σ : G, θ σ = 0) (B : ℂ) :
    group_convolution_form θ (fun τ => B + e τ) = group_convolution_form θ e := by
  have key : ∀ σ : G, ∑ τ : G, (B + e (σ * τ)) * starRingEnd ℂ (B + e τ) =
      (∑ τ : G, (B * starRingEnd ℂ B + B * starRingEnd ℂ (e τ) + e τ * starRingEnd ℂ B)) +
        ∑ τ : G, e (σ * τ) * starRingEnd ℂ (e τ) := by
    intro σ
    have hs : ∑ τ : G, e (σ * τ) * starRingEnd ℂ B = ∑ τ : G, e τ * starRingEnd ℂ B :=
      Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
    simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, hs]
    ring
  unfold group_convolution_form
  simp_rw [key, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add]

theorem convolution_perturbation_bound (θ φ e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖φ τ‖ ≤ a)
    (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖group_convolution_form θ (fun τ => φ τ + e τ) - group_convolution_form θ φ‖ ≤
      (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  unfold group_convolution_form
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hτ : ∀ τ : G, ‖(φ (σ * τ) + e (σ * τ)) * starRingEnd ℂ (φ τ + e τ) -
      φ (σ * τ) * starRingEnd ℂ (φ τ)‖ ≤ 2 * a * b + b ^ 2 := by
    intro τ
    have e1 : (φ (σ * τ) + e (σ * τ)) * starRingEnd ℂ (φ τ + e τ) -
        φ (σ * τ) * starRingEnd ℂ (φ τ) = φ (σ * τ) * starRingEnd ℂ (e τ) +
          e (σ * τ) * starRingEnd ℂ (φ τ) + e (σ * τ) * starRingEnd ℂ (e τ) := by
      rw [map_add]
      ring
    rw [e1]
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    have spectrum_bound : 0 ≤ a := (norm_nonneg _).trans (ha τ)
    have h_spect : 0 ≤ b := (norm_nonneg _).trans (hb τ)
    have m1 := mul_le_mul (ha (σ * τ)) (hb τ) (norm_nonneg _) spectrum_bound
    have double_poly_map := mul_le_mul (hb (σ * τ)) (ha τ) (norm_nonneg _) h_spect
    have implication_chain_3 := mul_le_mul (hb (σ * τ)) (hb τ) (norm_nonneg _) h_spect
    nlinarith
  calc _ ≤ ∑ τ : G, (2 * a * b + b ^ 2) := Finset.sum_le_sum fun τ _ => hτ τ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem negativity_witness_exists {θ : G → ℂ} (h : ¬ positive_definite θ) :
    ∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧ (group_convolution_form θ φ).re < 0 := by
  simp only [positive_definite, not_forall, not_le] at h
  obtain ⟨φ, hφ⟩ := h
  set c : ℝ := 1 + ∑ τ : G, ‖φ τ‖ with h_c_def
  have hc : 0 < c := by positivity
  refine ⟨fun τ => ((c⁻¹ : ℝ) : ℂ) * φ τ, fun τ => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc),
      inv_mul_le_iff₀ hc]
    have : ‖φ τ‖ ≤ ∑ τ : G, ‖φ τ‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (φ i)) (Finset.mem_univ τ)
    linarith
  · rw [convolution_scalar_linearity, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hφ

theorem convolution_real_part_decomposition {θ : G → ℂ} (hθ : ∀ σ, starRingEnd ℂ (θ σ) = θ σ) (φ : G → ℂ) :
    (group_convolution_form θ φ).re = (group_convolution_form θ (fun τ => ((φ τ).re : ℂ))).re +
      (group_convolution_form θ (fun τ => ((φ τ).im : ℂ))).re := by
  have hasFDeriv_im_of_hasDerivAt : ∀ σ, (θ σ).im = 0 := fun σ => by
    have := congrArg Complex.im (hθ σ)
    simp only [Complex.conj_im] at this
    linarith
  simp only [group_convolution_form, Complex.re_sum, Complex.mul_re, Complex.im_sum, hasFDeriv_im_of_hasDerivAt, zero_mul, sub_zero,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_add_distrib,
    ← mul_add]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

theorem real_valued_negativity_witness {θ : G → ℂ} (hθ : ∀ σ, starRingEnd ℂ (θ σ) = θ σ)
    (h : ¬ positive_definite θ) :
    ∃ x : G → ℝ, (∀ τ, |x τ| ≤ 1) ∧ (group_convolution_form θ (fun τ => (x τ : ℂ))).re < 0 := by
  obtain ⟨φ, hφ1, hφ⟩ := negativity_witness_exists h
  rw [convolution_real_part_decomposition hθ] at hφ
  by_cases hx : (group_convolution_form θ (fun τ => ((φ τ).re : ℂ))).re < 0
  · exact ⟨fun τ => (φ τ).re, fun τ => (Complex.abs_re_le_norm _).trans (hφ1 τ), hx⟩
  · refine ⟨fun τ => (φ τ).im, fun τ => (Complex.abs_im_le_norm _).trans (hφ1 τ), ?_⟩
    linarith

theorem analytic_order_convolution_identity (D : analytic_input_data sh) (T t : ℝ) (F : G → ℝ → ℝ) :
    ∑ k, (analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) * (D.dirichlet_cross_term T k F F t).re =
      (group_convolution_form (D.average_gap t) (fun τ => complex_exponential_integral T (F τ) t)).re := by
  have h1 : ∀ k, (analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) * (D.dirichlet_cross_term T k F F t).re =
      (((analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) : ℂ) * D.dirichlet_cross_term T k F F t).re :=
    fun k => (Complex.re_ofReal_mul _ _).symm
  simp_rw [h1, ← Complex.re_sum]
  congr 1
  simp only [analytic_input_data.dirichlet_cross_term, group_convolution_form, analytic_input_data.average_gap, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

end spectral_character_approximation.group_convolution_negativity
