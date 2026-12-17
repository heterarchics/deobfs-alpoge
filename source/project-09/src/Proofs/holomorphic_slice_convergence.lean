import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.holomorphic_slice_evaluation

variable {N : ℕ}

private def slice (i : Fin N) (z : ℂ) : complex_vector_main_multivariable_approximation (N + 1) := Fin.cons z (Pi.single i 1)

private def swap_properties (X : ℂ → complex_vector_main_multivariable_approximation N) (t : complex_vector_main_multivariable_approximation (N + 1)) : ℂ := ∑ i : Fin N, t i.succ * X (t 0) i

private lemma eval_slice_extracts_coordinate (X : ℂ → complex_vector_main_multivariable_approximation N) (i : Fin N) (z : ℂ) : swap_properties X (slice i z) = X z i := by
  simp [swap_properties, slice, Pi.single_apply]

private lemma slice_differentiable_holomorphic_slice_evaluation (i : Fin N) : Differentiable ℂ (slice i) := by
  rw [differentiable_pi]
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [slice, Fin.cons_zero]
    exact differentiable_id
  · simp only [slice, Fin.cons_succ]
    exact differentiable_const _

private lemma eval_differentiable_at_holomorphic_slice_evaluation (X : ℂ → complex_vector_main_multivariable_approximation N) (t : complex_vector_main_multivariable_approximation (N + 1)) (hX : DifferentiableAt ℂ X (t 0)) :
    DifferentiableAt ℂ (swap_properties X) t := by
  have h0 : DifferentiableAt ℂ (fun t : complex_vector_main_multivariable_approximation (N + 1) => X (t 0)) t :=
    hX.comp t (differentiableAt_apply (𝕜 := ℂ) 0 t)
  unfold swap_properties
  refine DifferentiableAt.fun_sum fun i _ => ?_
  have h1 : DifferentiableAt ℂ (fun t : complex_vector_main_multivariable_approximation (N + 1) => X (t 0) i) t :=
    differentiableAt_pi.1 h0 i
  exact (differentiableAt_apply (𝕜 := ℂ) i.succ t).mul h1

theorem locally_uniform_subsequence_convergence (hH : cauchy_integral_torus) (X : ℕ → ℂ → complex_vector_main_multivariable_approximation N)
    (hX : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1))
    (hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K) :
    ∃ (Y : ℂ → complex_vector_main_multivariable_approximation N) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ Y (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun k => X (σ k)) Y atTop (ball 0 1) := by
  set Ω : Set (complex_vector_main_multivariable_approximation (N + 1)) := {t | t 0 ∈ ball (0 : ℂ) 1} with h_omega
  have sym_implies : IsOpen Ω := isOpen_ball.preimage (continuous_apply 0)
  have h_nilpotent_2 : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (swap_properties (X k)) (ball y s) ∧
      ∀ z ∈ ball y s, ‖swap_properties (X k) z‖ ≤ b := by
    intro y hy
    have hy1 : ‖y 0‖ < 1 := by simpa [h_omega] using hy
    set s := (1 - ‖y 0‖) / 2 with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    obtain ⟨K, hK⟩ := hb (‖y 0‖ + s) (by rw [hs]; linarith)
    refine ⟨s, hs0, N * ((‖y‖ + s) * K), Eventually.of_forall fun k => ?_⟩
    have key : ∀ t ∈ ball y s, ‖t 0‖ ≤ ‖y 0‖ + s ∧ ‖t‖ ≤ ‖y‖ + s := by
      intro t ht
      have ht' : ‖t - y‖ < s := by rwa [mem_ball, dist_eq_norm] at ht
      have h1 : ‖t 0 - y 0‖ ≤ ‖t - y‖ := norm_le_pi_norm (t - y) 0
      constructor
      · calc ‖t 0‖ = ‖y 0 + (t 0 - y 0)‖ := by ring_nf
          _ ≤ ‖y 0‖ + ‖t 0 - y 0‖ := norm_add_le _ _
          _ ≤ ‖y 0‖ + s := by linarith
      · calc ‖t‖ = ‖y + (t - y)‖ := by ring_nf
          _ ≤ ‖y‖ + ‖t - y‖ := norm_add_le _ _
          _ ≤ ‖y‖ + s := by linarith
    constructor
    · intro t ht
      have h0 : t 0 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have := (key t ht).1
        rw [hs] at this
        linarith
      exact (eval_differentiable_at_holomorphic_slice_evaluation _ t ((hX k _ h0).differentiableAt (isOpen_ball.mem_nhds h0)))
        |>.differentiableWithinAt
    · intro t ht
      obtain ⟨h0, h1⟩ := key t ht
      have hK' : ‖X k (t 0)‖ ≤ K := hK k _ (by simpa using h0)
      unfold swap_properties
      calc ‖∑ i : Fin N, t i.succ * X k (t 0) i‖ ≤ ∑ i : Fin N, ‖t i.succ * X k (t 0) i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (‖y‖ + s) * K := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul]
          exact mul_le_mul ((norm_le_pi_norm t i.succ).trans h1) ((norm_le_pi_norm _ i).trans hK')
            (norm_nonneg _) (by positivity)
        _ = N * ((‖y‖ + s) * K) := by simp
  obtain ⟨g, σ, hσ, hg, hconv⟩ := (hH (N + 1) Ω sym_implies).2 (fun k => swap_properties (X k)) h_nilpotent_2
  have hmaps : ∀ i : Fin N, MapsTo (slice i) (ball (0 : ℂ) 1) Ω := by
    intro i z hz
    simpa [h_omega, slice] using hz
  have hypothesis_name : ∀ i : Fin N, TendstoLocallyUniformlyOn (fun k z => X (σ k) z i) (fun z => g (slice i z)) atTop
      (ball 0 1) := by
    intro i
    have := hconv.comp (slice i) (hmaps i) (slice_differentiable_holomorphic_slice_evaluation i).continuous.continuousOn
    simpa [Function.comp_def, eval_slice_extracts_coordinate] using this
  refine ⟨fun z i => g (slice i z), σ, hσ, ?_, ?_⟩
  · exact differentiableOn_pi.2 fun i => hg.comp (slice_differentiable_holomorphic_slice_evaluation i).differentiableOn (hmaps i)
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    have hc := fun i => (Metric.tendstoLocallyUniformlyOn_iff.1 (hypothesis_name i)) ε hε z hz
    choose t ht homogeneous_form_eval_diophantine_approximation_main_2 using hc
    refine ⟨⋂ i, t i, Filter.iInter_mem.2 ht, ?_⟩
    filter_upwards [Filter.eventually_all.2 homogeneous_form_eval_diophantine_approximation_main_2] with k hk w hw
    rw [dist_pi_lt_iff hε]
    intro i
    exact hk i w (Set.mem_iInter.1 hw i)

end bounded_height_framework.main_multivariable_approximation.holomorphic_slice_evaluation
