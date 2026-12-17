import Mathlib
import Proofs.abc_approximation_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_polynomial_construction

open Metric

noncomputable section

theorem td_condition_monotone_in_kappa {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : rank_bound_inequality μ κ ρ f ζ) : rank_bound_inequality μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖embed_right_real l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem td_condition_local_agreement {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : rank_bound_inequality μ κ ρ f ζ) :
    rank_bound_inequality μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have homogeneous_form_eval_diophantine_approximation_main_2 : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have intertwining_structured_decomposition_partition_2 : ∀ l : ℕ, embed_right_real l f ζ = embed_right_real l f' ζ := fun l => by
    unfold abc_analytic_foundation.embed_right_real
    rw [homogeneous_form_eval_diophantine_approximation_main_2.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← intertwining_structured_decomposition_partition_2 l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← intertwining_structured_decomposition_partition_2 l]
  exact hb t ht

theorem vanishing_implies_zero_derivative {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : embed_right_real l f ζ = 0 := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold abc_analytic_foundation.embed_right_real
  rw [homogeneous_form_eval_diophantine_approximation_main_2.iteratedDeriv_eq l]
  simp

theorem upper_bound_abc_polynomial_construction (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : scaled_length μ κ ≤ 1 := by
  unfold scaled_length
  have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end abc_analytic_foundation.A.abc_polynomial_construction

namespace abc_analytic_foundation.A

open Metric abc_analytic_foundation.A.abc_polynomial_construction

theorem main_composite_result_abc_approximation_bounds (h1 : uniform_nonvanishing_bound_abc_approximation_bounds_2) (reduction_coordinate_height_dichotomy : height_bound_thue_siegel) (hmono : abc_analytic_foundation.coverable_monotone_abc_analytic_foundation) (h_product_bound_7 : abc_analytic_foundation.coverable_iUnion_abc_analytic_foundation) : covering_bound_linear_combination_abc_approximation_bounds_2 := by
  intro N g m p hg
  obtain ⟨μ, κ, rank_bound_inequality_2⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set h_kappa_witness := max κ 1 with h_kappa_ge_one
  have h_one_le : 1 ≤ h_kappa_witness := le_max_right _ _
  obtain ⟨functor_preserves_tg, zeta_derivation⟩ := reduction_coordinate_height_dichotomy μ h_kappa_witness m p
  have hθ : 0 < scaled_length μ h_kappa_witness := positive_abc_approximation_bounds μ h_kappa_witness h_one_le
  have h_theta_le_bound : scaled_length μ h_kappa_witness ≤ 1 := upper_bound_abc_polynomial_construction μ h_kappa_witness h_one_le
  have hε : 0 < scaled_length μ h_kappa_witness * (1 / 8) / 2 := by positivity
  obtain ⟨t, height_one_spectrum_of_maximal, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * functor_preserves_tg, ?_⟩
  intro ι _ J _ c w r η hι left_kernel_of_one_minus_eps hc kernel_nonzero hr0 hr1 h_cc_nonzero eta_le_one_2
  let e := htf.toFinset.equivFin
  let is_rat_of : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have h_val_ideal : ∀ j, is_rat_of j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    height_one_spectrum_of_maximal (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, auxiliary_structure_for_height_bound c r η (ball (is_rat_of j) (scaled_length μ h_kappa_witness * (1 / 8) / 2))
      (functor_preserves_tg * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have norm_nonneg_z := h_val_ideal j
    rw [mem_closedBall] at norm_nonneg_z
    have h_ball_subset_3 : ball (is_rat_of j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply zeta_derivation ι J c (is_rat_of j) (1 / 8) r η hι left_kernel_of_one_minus_eps (by norm_num) ?_ ?_ hr0 hr1 h_cc_nonzero eta_le_one_2
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have h_zeta_in_k : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (is_rat_of j) 0
          nlinarith
        have htd := td_condition_monotone_in_kappa (by norm_num) (le_max_left κ 1) (rank_bound_inequality_2 (w a α) hz ζ h_zeta_in_k)
        refine td_condition_local_agreement isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at h_zeta_in_k
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_ball_subset_3 hz')]
        exact hz z (h_ball_subset_3 hz')
    · intro a
      obtain ⟨α, q, hq, h_q_ne_zero_2⟩ := kernel_nonzero a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have h_zeta_in_k : is_rat_of j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, implies_hecke_eigenvec_and_sl2_triple_3, -⟩ := rank_bound_inequality_2 (w a α) hz (is_rat_of j) h_zeta_in_k
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply implies_hecke_eigenvec_and_sl2_triple_3
      refine vanishing_implies_zero_derivative (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_ball_subset_3 hz')]
      exact cubic_diophantine_bound_for_helper_fn z hz'
  have hU := h_product_bound_7 ι J c r η htf.toFinset.card (fun j => ball (is_rat_of j) (scaled_length μ h_kappa_witness * (1 / 8) / 2))
    (fun _ => functor_preserves_tg * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
  refine hmono ι J c r r η η _ _ _ _ le_rfl le_rfl ?_ ?_ hU
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    show z ∈ ball ((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) _
    rw [Equiv.symm_apply_apply]
    exact hzx
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    ring

end abc_analytic_foundation.A
