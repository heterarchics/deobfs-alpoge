import Mathlib
import Proofs.abc_approximation_weighted
import Proofs.coverable_bound_monotonicity
import Proofs.abc_approximation_bounds_2
import Proofs.taylor_remainder_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_polynomial_construction

open Metric abc_analytic_foundation.A.abc_counting_estimates

noncomputable section

theorem ball_implies_component_bounds {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem ball_subset_upper_half_plane_abc_polynomial_construction {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ upper_half_plane_abc_analytic_foundation := fun z hz => by
  have := (ball_implies_component_bounds hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def unit_square_strip (parameter_y_at_least_one : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ parameter_y_at_least_one ≤ u.im ∧ u.im ≤ parameter_y_at_least_one + 1}

theorem unit_square_strip_is_compact (parameter_y_at_least_one : ℝ) : IsCompact (unit_square_strip parameter_y_at_least_one) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|parameter_y_at_least_one| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |parameter_y_at_least_one| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases parameter_y_at_least_one <;> linarith
    linarith

theorem bounded_composition_estimate (reduction_coordinate_height_dichotomy : height_bound_thue_siegel) (h7 : wronskian_nonvanishing_implies_condition) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ upper_half_plane_abc_analytic_foundation, c a u α = weighted_polynomial_sum_abc_approximation_bounds g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ upper_half_plane_abc_analytic_foundation, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ residual_vector parameter_y_at_least_one : ℝ,
      auxiliary_structure_for_height_bound c r η (R ∩ {u | residual_vector ≤ u.im ∧ u.im ≤ parameter_y_at_least_one})
        ((max (parameter_y_at_least_one - residual_vector) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, mul_le_scaled_4⟩ := h7 N δ g hg
  set h_kappa_witness := max κ 1 with h_kappa_ge_one
  have h_one_le_2 : 1 ≤ h_kappa_witness := le_max_right _ _
  obtain ⟨existence_of_good_step, zeta_derivation⟩ := reduction_coordinate_height_dichotomy μ h_kappa_witness m p
  have hθ : 0 < root_element μ h_kappa_witness := positive_abc_approximation_bounds μ h_kappa_witness h_one_le_2
  have h_theta_le_bound : root_element μ h_kappa_witness ≤ 1 := upper_bound_abc_polynomial_construction μ h_kappa_witness h_one_le_2
  have hε : 0 < root_element μ h_kappa_witness * (1 / 4) / 2 := by positivity
  obtain ⟨t, height_one_spectrum_of_maximal, htf, hcov⟩ := finite_cover_balls_of_compact (unit_square_strip_is_compact 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * existence_of_good_step) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι left_kernel_of_one_minus_eps hc kernel_nonzero hr0 hr1 h_cc_nonzero eta_le_one_2 residual_vector parameter_y_at_least_one
  have nonvanishing_log_representation : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ h_cc_nonzero]; linarith)
  have h_n_inl : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ obtain_laurent ∈ R, auxiliary_structure_for_height_bound c r η (ball obtain_laurent (root_element μ h_kappa_witness * (1 / 4) / 2))
      (existence_of_good_step * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro obtain_laurent zeta_nonneg
    obtain ⟨preimage_in_domain, h_deriv, hasFDeriv_im_of_hasDerivAt⟩ := zeta_nonneg
    have h_ball_subset_3 : ball obtain_laurent (3 * (1 / 4)) ⊆ upper_half_plane_abc_analytic_foundation := ball_subset_upper_half_plane_abc_polynomial_construction (by linarith)
    apply zeta_derivation ι J c obtain_laurent (1 / 4) r η hι left_kernel_of_one_minus_eps (by norm_num) ?_ ?_ hr0 hr1 h_cc_nonzero eta_le_one_2
    · intro a α
      by_cases hz : ∃ u ∈ upper_half_plane_abc_analytic_foundation, weighted_polynomial_sum_abc_approximation_bounds g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := ball_implies_component_bounds hζ
        rw [abs_lt] at hr hi
        have zeta_in_lie_algebra : ζ ∈ circuit_decomposition_def := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := monotonicity_in_parameters_holds _ _ _ _ _ _ _ (mul_le_scaled_4 (w a α) hz ζ zeta_in_lie_algebra) le_rfl (le_max_left κ 1)
        refine td_condition_local_agreement abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor (by norm_num) (ball_subset_upper_half_plane_abc_polynomial_construction ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := zeta_in_lie_algebra.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_ball_subset_3 hz')]
        exact hz z (h_ball_subset_3 hz')
    · intro a
      obtain ⟨α, u, hu, u_ne_zero⟩ := kernel_nonzero a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ upper_half_plane_abc_analytic_foundation, weighted_polynomial_sum_abc_approximation_bounds g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have zeta_in_lie_algebra : obtain_laurent ∈ circuit_decomposition_def := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, implies_hecke_eigenvec_and_sl2_triple_3, -⟩ := mul_le_scaled_4 (w a α) hz obtain_laurent zeta_in_lie_algebra
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply implies_hecke_eigenvec_and_sl2_triple_3
      refine vanishing_implies_zero_derivative (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_ball_subset_3 hz')]
      exact cubic_diophantine_bound_for_helper_fn z hz'
  have height_product_bound_height_invariance_and_dependence : ∀ parameter_y_at_least_one : ℝ, 1 ≤ parameter_y_at_least_one → auxiliary_structure_for_height_bound c r η (unit_square_strip parameter_y_at_least_one)
      (max ((htf.toFinset.card : ℝ) * existence_of_good_step) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro parameter_y_at_least_one hy1
    let e := htf.toFinset.equivFin
    let shift_by_neg_mean : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((parameter_y_at_least_one - 1 : ℝ) : ℂ) * Complex.I
    have h_val_ideal : ∀ j, shift_by_neg_mean j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := height_one_spectrum_of_maximal (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [shift_by_neg_mean] <;> linarith
    have hU := coverable_iUnion_abc_approximation_bounds ι J c r η htf.toFinset.card
      (fun j => ball (shift_by_neg_mean j) (root_element μ h_kappa_witness * (1 / 4) / 2))
      (fun _ => existence_of_good_step * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (shift_by_neg_mean j) (h_val_ideal j))
    refine subset_monotone_bound c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have coordinate_satisfies_H : z - ((parameter_y_at_least_one - 1 : ℝ) : ℂ) * Complex.I ∈ unit_square_strip 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov coordinate_satisfies_H)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((parameter_y_at_least_one - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * existence_of_good_step) 0
      nlinarith
  obtain ⟨S, hS, local_smoothness⟩ := floor_finite_range 1 residual_vector parameter_y_at_least_one one_pos
  have := fiber_product_bound_abc_counting_estimates c r η (R ∩ {u | residual_vector ≤ u.im ∧ u.im ≤ parameter_y_at_least_one}) (fun u => ⌊u.im / 1⌋) S
    (max (parameter_y_at_least_one - residual_vector) 0 + 2) (max ((htf.toFinset.card : ℝ) * existence_of_good_step) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => local_smoothness u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine subset_monotone_bound c r η (height_product_bound_height_invariance_and_dependence (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end abc_analytic_foundation.A.abc_polynomial_construction
