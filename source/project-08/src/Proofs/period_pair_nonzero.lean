module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open diophantine_approximation_height_bounds

namespace main_hypothesis_bundle_set_a

private theorem period_pair_first_period_nonzero (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem period_pair_omega2_nonzero_period_pair_nonzero_and_norm_bounds (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private theorem period_pair_half_shift_identity (Λ : PeriodPair) (p : ℕ) [NeZero p] (a ζ : ℂ) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, a] : Fin 2 → ℂ) =
      period_pair_shifted_point Λ p (p * ζ / Λ.ω₁) (p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁) := by
  have h₁ := period_pair_first_period_nonzero Λ
  have h₂ := period_pair_omega2_nonzero_period_pair_nonzero_and_norm_bounds Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  funext i
  fin_cases i <;> simp [period_pair_shifted_point] <;> field_simp

private theorem period_pair_norm_bounds (Λ : PeriodPair) (p a : ℕ) (r : ℝ) (ζ : ℂ) (h_main_bound : good_basis_structure_valuation_transcendence_main Λ)
    (h : p * (a + 1) * ‖ζ‖ ≤ r * ‖Λ.ω₁‖) :
    ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
      ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
  have h₁ : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (period_pair_first_period_nonzero Λ)
  have h₂ : ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ := h_main_bound.1
  have hz := norm_nonneg ζ
  have hA : ‖(p : ℂ) * ζ / Λ.ω₁‖ = p * ‖ζ‖ / ‖Λ.ω₁‖ := by simp
  have hB : ‖(p : ℂ) * a * ζ / Λ.ω₂‖ = p * a * ‖ζ‖ / ‖Λ.ω₂‖ := by simp
  have hB' : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₂‖ ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ :=
    div_le_div_of_nonneg_left (by positivity) h₁ h₂
  have hsum : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₁‖ + p * ‖ζ‖ / ‖Λ.ω₁‖ ≤ r := by
    rw [← add_div, div_le_iff₀ h₁]; nlinarith
  have hpa : (0 : ℝ) ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  have hp1 : (0 : ℝ) ≤ p * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  refine ⟨by rw [hA]; linarith, by rw [hB]; linarith, ?_⟩
  calc _ ≤ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ + ‖(p : ℂ) * ζ / Λ.ω₁‖ := norm_sub_le _ _
    _ ≤ r := by rw [hA, hB]; linarith

end main_hypothesis_bundle_set_a

open main_hypothesis_bundle_set_a in
theorem period_pair_main_hypothesis_bundle : main_hypothesis_bundle_set_a := by
  intro hAn is_open_n degree_upper_bound p _ Λ c S S' Φ a k n r R E σ hp h_main_bound hn hR hσ hrn h_r_le_r_pow4 h_has_fderiv_2 hS hΦ fiber_product_construction
  set F : ℂ → ℂ := fun ζ => weierstrass_sum Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)])
    with hF
  have h_j_bound_2 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
        ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    refine period_pair_norm_bounds Λ p a r ζ h_main_bound (le_trans ?_ h_has_fderiv_2)
    gcongr
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 R) := by
    intro ζ hζ
    obtain ⟨ht, hu, -⟩ := h_j_bound_2 ζ hζ
    have degree_bound_eq_2 : ∀ (i : Fin 2) (b : Fin 2 → ZMod p),
        (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ) i + lattice_point_from_zmod_pair Λ b ∉
          Λ.lattice := by
      intro i b
      rw [period_pair_half_shift_identity Λ p]
      fin_cases i
      · simpa [period_pair_shifted_point] using is_open_n p Λ 0 _ b hp h_main_bound (ht.trans h_r_le_r_pow4)
      · simpa [period_pair_shifted_point] using is_open_n p Λ 1 _ b hp h_main_bound (hu.trans h_r_le_r_pow4)
    have hg : DifferentiableAt ℂ
        (fun ζ : ℂ => (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ)) ζ :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const _)
    exact ((hAn p Λ c _ degree_bound_eq_2).differentiableAt.comp ζ hg).differentiableWithinAt
  have hbound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖F ζ‖ ≤ E / σ ^ 2 := by
    intro ζ hζ
    obtain ⟨ht, hu, hs⟩ := h_j_bound_2 ζ hζ
    set t : ℂ := p * ζ / Λ.ω₁
    set s : ℂ := p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁
    have height_one_spectrum_of_maximal : t + s = p * a * ζ / Λ.ω₂ := by ring
    have pred_trace : ‖t‖ ≤ r := ht
    have h_sigma_2 : ‖t + s‖ ≤ r := by rw [height_one_spectrum_of_maximal]; exact hu
    have hasFDeriv_im_of_hasDerivAt : |t.im| ≤ 1 / n := (Complex.abs_im_le_norm t).trans (pred_trace.trans hrn)
    have complex_sign_to_zmod2 : Φ t s = S t * S' (t + s) * F ζ := by
      rw [fiber_product_construction t s (pred_trace.trans h_r_le_r_pow4) (h_sigma_2.trans h_r_le_r_pow4), hF]
      simp only
      rw [period_pair_half_shift_identity Λ p]
    have hE := hΦ t s hasFDeriv_im_of_hasDerivAt hs
    obtain ⟨hS₁, -⟩ := hS t pred_trace
    obtain ⟨-, hS₂⟩ := hS (t + s) h_sigma_2
    rw [complex_sign_to_zmod2, norm_mul, norm_mul] at hE
    rw [le_div_iff₀ (by positivity)]
    have hF0 := norm_nonneg (F ζ)
    calc ‖F ζ‖ * σ ^ 2 = σ * σ * ‖F ζ‖ := by ring
      _ ≤ ‖S t‖ * ‖S' (t + s)‖ * ‖F ζ‖ := by gcongr
      _ ≤ E := hE
  have hC := degree_upper_bound F R (E / σ ^ 2) k hR hdiff hbound
  show ‖iteratedDeriv k F 0‖ ≤ _
  calc _ ≤ _ := hC
    _ = k.factorial * E / (σ ^ 2 * R ^ k) := by ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem
