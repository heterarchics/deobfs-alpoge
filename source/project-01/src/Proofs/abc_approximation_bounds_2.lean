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
  have h0 : 0 ≤ ‖complex_adjoint_map l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem td_condition_local_agreement {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : rank_bound_inequality μ κ ρ f ζ) :
    rank_bound_inequality μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have aeval_homogeneous_scaling_independence_valuation : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have intertwining_structured_decomposition_partition_2 : ∀ l : ℕ, complex_adjoint_map l f ζ = complex_adjoint_map l f' ζ := fun l => by
    unfold abc_analytic_foundation.complex_adjoint_map
    rw [aeval_homogeneous_scaling_independence_valuation.iteratedDeriv_eq l]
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
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : complex_adjoint_map l f ζ = 0 := by
  have aeval_homogeneous_scaling_independence_valuation : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold abc_analytic_foundation.complex_adjoint_map
  rw [aeval_homogeneous_scaling_independence_valuation.iteratedDeriv_eq l]
  simp

theorem upper_bound_abc_polynomial_construction (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : root_element μ κ ≤ 1 := by
  unfold root_element
  have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end abc_analytic_foundation.A.abc_polynomial_construction

namespace abc_analytic_foundation.A

open Metric abc_analytic_foundation.A.abc_polynomial_construction

theorem main_composite_result_abc_approximation_bounds (h1 : uniform_nonvanishing_bound_abc_approximation_bounds_2) (reduction_coordinate_height_dichotomy : height_bound_thue_siegel) (hmono : abc_analytic_foundation.coverable_monotone_abc_analytic_foundation) (h_product_bound_5 : abc_analytic_foundation.coverable_iUnion_abc_analytic_foundation) : covering_bound_linear_combination_abc_approximation_bounds_2 := by
  intro N g m p hg
  obtain ⟨μ, κ, rank_bound_inequality_2⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set h_kappa_witness := max κ 1 with h_kappa_ge_one
  have h_one_le_2 : 1 ≤ h_kappa_witness := le_max_right _ _
  obtain ⟨existence_of_good_step, zeta_derivation⟩ := reduction_coordinate_height_dichotomy μ h_kappa_witness m p
  have hθ : 0 < root_element μ h_kappa_witness := positive_abc_approximation_bounds μ h_kappa_witness h_one_le_2
  have h_theta_le_bound : root_element μ h_kappa_witness ≤ 1 := upper_bound_abc_polynomial_construction μ h_kappa_witness h_one_le_2
  have hε : 0 < root_element μ h_kappa_witness * (1 / 8) / 2 := by positivity
  obtain ⟨t, height_one_spectrum_of_maximal, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * existence_of_good_step, ?_⟩
  intro ι _ J _ c w r η hι left_kernel_of_one_minus_eps hc kernel_nonzero hr0 hr1 h_cc_nonzero eta_le_one_2
  let e := htf.toFinset.equivFin
  let shift_by_neg_mean : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have h_val_ideal : ∀ j, shift_by_neg_mean j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    height_one_spectrum_of_maximal (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, auxiliary_structure_for_height_bound c r η (ball (shift_by_neg_mean j) (root_element μ h_kappa_witness * (1 / 8) / 2))
      (existence_of_good_step * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have norm_nonneg_z := h_val_ideal j
    rw [mem_closedBall] at norm_nonneg_z
    have h_ball_subset_3 : ball (shift_by_neg_mean j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply zeta_derivation ι J c (shift_by_neg_mean j) (1 / 8) r η hι left_kernel_of_one_minus_eps (by norm_num) ?_ ?_ hr0 hr1 h_cc_nonzero eta_le_one_2
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have h_zeta_in_k : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (shift_by_neg_mean j) 0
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
      have h_zeta_in_k : shift_by_neg_mean j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, implies_hecke_eigenvec_and_sl2_triple_3, -⟩ := rank_bound_inequality_2 (w a α) hz (shift_by_neg_mean j) h_zeta_in_k
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply implies_hecke_eigenvec_and_sl2_triple_3
      refine vanishing_implies_zero_derivative (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_ball_subset_3 hz')]
      exact cubic_diophantine_bound_for_helper_fn z hz'
  have hU := h_product_bound_5 ι J c r η htf.toFinset.card (fun j => ball (shift_by_neg_mean j) (root_element μ h_kappa_witness * (1 / 8) / 2))
    (fun _ => existence_of_good_step * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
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
