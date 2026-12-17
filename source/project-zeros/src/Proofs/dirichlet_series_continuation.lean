module

public import Proofs.smoothed_log_lipschitz
public import Proofs.laplace_transform_analytic_2

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem continuous_agreement_at_point {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {s₀ : ℂ}
    (hs₀ : s₀ ∈ U) (hf : ContinuousAt f s₀) (hg : ContinuousAt g s₀)
    (h : ∀ s ∈ U, s ≠ 1 → s ≠ 2 → s ≠ 3 → f s = g s) : f s₀ = g s₀ := by
  have kernel_nonzero_2 : ∀ k : ℂ, ∀ᶠ s in 𝓝[≠] s₀, s ≠ k := by
    intro k
    by_cases hk : s₀ = k
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hk)
  have homogeneous_form_eval_diophantine_approximation_main_2 : f =ᶠ[𝓝[≠] s₀] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀), kernel_nonzero_2 1, kernel_nonzero_2 2,
      kernel_nonzero_2 3] with s hs h1 h2 h3
    exact h s hs h1 h2 h3
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' homogeneous_form_eval_diophantine_approximation_main_2.symm)

theorem dirichlet_series_meromorphic_continuation {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |third_order_smoothed_derivative a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  obtain ⟨L, hL⟩ := lipschitz_on_with_bounded_coefficients ha ha' hα hα'
  set D := smoothed_log_integral a α with hD
  set S := third_order_smoothed_derivative a α with hS
  have h_s_def_2 : S = exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] D := rfl
  have h_pos_9 : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  obtain ⟨L', hL'⟩ := integral_transform_lipschitz_preservation (a := ![12, -24, 12]) h_pos_9 hL
  rw [← h_s_def_2] at hL'
  have hSc : ContinuousOn S (Ioi 0) := hL'.continuousOn.mono Ioi_subset_Ici_self
  set R : ℂ → ℂ := laplace_transform_analyticity.laplace_transform_laplace_transform_analyticity (fun t => ((S t - ℓ : ℝ) : ℂ)) with hR
  have obtain_pair_4 : ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn (hSc.sub continuousOn_const)).mul
        (by fun_prop)
    refine (hint (-σ) (by linarith)).mono' hmeas (ae_of_all _ fun t => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp
  have h_has_fderiv_2 : DifferentiableOn ℂ R {s : ℂ | -δ < s.re} := laplace_transform_analyticity.laplace_transform_differentiable obtain_pair_4
  set cone_pullback_descent : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) with log_ratio_nonneg_2
  have h_sigma_positive : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => (D t : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have h1 := laplace_transform_lipschitz.laplace_transform_integrability_lipschitz (laplace_transform_lipschitz.lipschitz_on_with_max_extension hL)
      (z := (σ : ℂ)) (by simpa using hσ)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) < t := ht
    simp only [max_eq_left ht'.le]
  have h_differentiable_on_cone : DifferentiableOn ℂ cone_pullback_descent {s : ℂ | 0 < s.re} := laplace_transform_analyticity.laplace_transform_differentiable h_sigma_positive
  have h_finrank_le_s : ∀ s : ℂ, 0 < s.re →
      ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t) = ℓ / s + R s := by
    intro s hs
    have hR1 : IntegrableOn (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      laplace_transform_analyticity.integrable_laplace_half_plane obtain_pair_4 (by linarith)
    have hE : IntegrableOn (fun t : ℝ => (ℓ : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).const_mul _
    have hsplit : ∀ t : ℝ, (S t : ℂ) * Complex.exp (-s * t) =
        ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) + (ℓ : ℂ) * Complex.exp (-s * t) := by
      intro t
      push_cast
      ring
    have hRs : R s = ∫ t in Ioi (0 : ℝ), ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) := rfl
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    simp_rw [hsplit]
    rw [integral_add hR1 hE, integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0, ← hRs]
    field_simp
    simp
    ring
  have log_bound_8 : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s ≠ 2 → s ≠ 3 →
      cone_pullback_descent s = ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
        (12 * cone_pullback_descent 1 * ((2 - s) * (3 - s)) - 24 * cone_pullback_descent 2 * ((1 - s) * (3 - s)) +
          12 * cone_pullback_descent 3 * ((1 - s) * (2 - s)))) / 24 := by
    intro s hs h1 h2 h3
    have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
      intro k
      fin_cases k <;> simpa
    have exp_nilpotent_intertiner := laplace_transform_of_integral_transform (a := ![12, -24, 12]) h_pos_9 hL hs hsr
    rw [← h_s_def_2, h_finrank_le_s s hs] at exp_nilpotent_intertiner
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg] at exp_nilpotent_intertiner
    have e1 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-1 * t)) = cone_pullback_descent 1 := rfl
    have e2 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-2 * t)) = cone_pullback_descent 2 := rfl
    have eval_rename_sum_inr_eq_aeval_map : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-3 * t)) = cone_pullback_descent 3 := rfl
    have e_image_finset : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) = cone_pullback_descent s := rfl
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, e_image_finset] at exp_nilpotent_intertiner
    have h_coeff_eq_5 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h2' : (2 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have h_g3_fixed : (3 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    rw [exp_nilpotent_intertiner]
    field_simp
    ring
  set G : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
    (12 * cone_pullback_descent 1 * ((2 - s) * (3 - s)) - 24 * cone_pullback_descent 2 * ((1 - s) * (3 - s)) +
      12 * cone_pullback_descent 3 * ((1 - s) * (2 - s)))) / 24 with hG
  have cubic_diophantine_bound_for_helper_fn : ∀ s : ℂ, 0 < s.re → cone_pullback_descent s = G s := by
    intro s₀ hs₀
    have hs0 : s₀ ≠ 0 := by
      rintro rfl
      simp at hs₀
    have h_intro_var_28 : DifferentiableAt ℂ R s₀ :=
      h_has_fderiv_2.differentiableAt ((laplace_transform_analyticity.half_plane_is_open_laplace_transform_analyticity (-δ)).mem_nhds (by simp only [mem_ofPred_eq]; linarith))
    have h_cone_differentiable : DifferentiableAt ℂ cone_pullback_descent s₀ :=
      h_differentiable_on_cone.differentiableAt ((laplace_transform_analyticity.half_plane_is_open_laplace_transform_analyticity 0).mem_nhds hs₀)
    refine continuous_agreement_at_point (laplace_transform_analyticity.half_plane_is_open_laplace_transform_analyticity 0) hs₀ h_cone_differentiable.continuousAt
      ?_ (fun s hs h1 h2 h3 => log_bound_8 s hs h1 h2 h3)
    have hc : ContinuousAt (fun s : ℂ => ℓ / s + R s) s₀ :=
      (continuousAt_const.div continuousAt_id hs0).add h_intro_var_28.continuousAt
    simp only [hG]
    fun_prop
  set V : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) +
    s * (12 * cone_pullback_descent 1 * ((2 - s) * (3 - s)) - 24 * cone_pullback_descent 2 * ((1 - s) * (3 - s)) +
      12 * cone_pullback_descent 3 * ((1 - s) * (2 - s)))) / 24 with hV
  have deriv_norm_bound : DifferentiableOn ℂ V {s : ℂ | -δ < s.re} := by
    intro s hs
    have h_intro_var_28 : DifferentiableAt ℂ R s := h_has_fderiv_2.differentiableAt ((laplace_transform_analyticity.half_plane_is_open_laplace_transform_analyticity (-δ)).mem_nhds hs)
    simp only [hV]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have h_cone_pullback : ∀ s : ℂ, 0 < s.re → s * cone_pullback_descent s = V s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    rw [cubic_diophantine_bound_for_helper_fn s hs]
    simp only [hG, hV]
    field_simp
  refine ⟨fun w => w ^ 2 * V (w - 1) + (w + 1) * α, ?_, ?_⟩
  · intro w hw
    have hw' : w - 1 ∈ {s : ℂ | -δ < s.re} := by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hw ⊢
      linarith
    have diff_at_shift : DifferentiableAt ℂ V (w - 1) :=
      deriv_norm_bound.differentiableAt ((laplace_transform_analyticity.half_plane_is_open_laplace_transform_analyticity (-δ)).mem_nhds hw')
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => V (w - 1)) w :=
      diff_at_shift.comp w (differentiableAt_id.sub_const 1)
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · intro w hw
    have hs : 0 < (w - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hs0 : w - 1 ≠ 0 := by
      intro h0
      rw [h0] at hs
      simp at hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hw
    have hE := laplace_transform_prime_sum_formula ha ha' (α := α) hs
    rw [sub_add_cancel] at hE
    have h_k_exists_2 : cone_pullback_descent (w - 1) = 1 / (w - 1) * ((w ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1)) := hE
    have h2 := h_cone_pullback (w - 1) hs
    rw [h_k_exists_2] at h2
    simp only
    rw [← h2]
    field_simp
    ring

end additive_combinatorics_sieve
