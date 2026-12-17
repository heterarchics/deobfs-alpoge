import Mathlib
import Proofs.abc_approximation_bounds
import Proofs.taylor_remainder_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace abc_analytic_foundation.A.abc_sig_identities

theorem holomorphic_factorization_abc_sig_identities (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ U ∧ f z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ t, f t = (∏ z ∈ F, (t - z)) * g t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨f, hf, fun t => by simp⟩
  | insert a F ha ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hF z (Finset.mem_insert_of_mem hz))
    have haF := hF a (Finset.mem_insert_self a F)
    have hga : g a = 0 := by
      have h1 := hfg a
      rw [haF.2] at h1
      have hp : (∏ z ∈ F, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        rw [sub_eq_zero] at h
        subst h
        exact ha hz
      exact (mul_eq_zero.mp h1.symm).resolve_left hp
    refine ⟨dslope g a, (Complex.differentiableOn_dslope (hU.mem_nhds haF.1)).mpr hg, fun t => ?_⟩
    have h2 := sub_smul_dslope g a t
    rw [hga, sub_zero, smul_eq_mul] at h2
    rw [hfg t, Finset.prod_insert ha, ← h2]
    ring

theorem mul_sixteen_kappa_pow_eight (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : root_element μ κ * (16 * κ * 8 ^ (μ + 1)) = 1 := by
  unfold root_element
  exact one_div_mul_cancel (by positivity)

theorem sixteen_le_sixteen_kappa_pow_eight (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 16 ≤ 16 * κ * 8 ^ (μ + 1) := by
  have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  nlinarith

end abc_analytic_foundation.A.abc_sig_identities

namespace abc_analytic_foundation.A

open abc_analytic_foundation.A.abc_sig_identities

theorem taylor_bound_implies_zero_count_bound (h0 : taylor_coefficient_bound_abc_approximation_bounds) : coeff_map_ideal_image := by
  intro μ κ ρ f ζ hρ rank_bound_inequality_2
  obtain ⟨hκ, hdiff, l, hl, implies_hecke_eigenvec_and_sl2_triple_3, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := rank_bound_inequality_2
  set θ := root_element μ κ with h_theta_def
  have hθ : 0 < θ := positive_abc_approximation_bounds μ κ hκ
  have theta_kappa_eq_one : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := mul_sixteen_kappa_pow_eight μ κ hκ
  have hX := sixteen_le_sixteen_kappa_pow_eight μ κ hκ
  have h_theta_le : θ ≤ 1 / 16 := by nlinarith
  by_contra hcon
  have h1 : ((μ : ℕ∞) + 1) ≤ {z | z ∈ ball ζ (θ * ρ) ∧ f z = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge hcon)
  obtain ⟨T, sub_mem_span, hTcard⟩ := Set.exists_subset_encard_eq h1
  have h_encard_eq : T.encard = ((μ + 1 : ℕ) : ℕ∞) := by rw [hTcard]; push_cast; rfl
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe h_encard_eq).exists_finset_coe
  have h_card_le_g : F.card = μ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at h_encard_eq
    exact_mod_cast h_encard_eq
  have h_factorization_3 : ∀ z ∈ F, ‖z - ζ‖ < θ * ρ ∧ f z = 0 := fun z hz => by
    have h := sub_mem_span (Finset.mem_coe.mpr hz)
    exact ⟨by simpa [mem_ball, dist_eq_norm] using h.1, h.2⟩
  obtain ⟨g, hg, hfg⟩ := holomorphic_factorization_abc_sig_identities f (ball ζ (2 * ρ)) isOpen_ball hdiff F (fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm]; nlinarith [(h_factorization_3 z hz).1], (h_factorization_3 z hz).2⟩)
  set M := κ * ‖complex_adjoint_map l f ζ‖ * ρ ^ l with hM
  have h_pow_bound_6 : 0 < (ρ / 2) ^ (μ + 1) := by positivity
  have h_sphere_subset : ∀ t ∈ sphere ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    rw [mem_sphere, dist_eq_norm] at ht
    have H_product_rule : (ρ / 2) ^ (μ + 1) ≤ ‖∏ z ∈ F, (t - z)‖ := by
      rw [norm_prod, ← h_card_le_g, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have hz' := (h_factorization_3 z hz).1
      have h3 := norm_sub_norm_le (t - ζ) (z - ζ)
      rw [sub_sub_sub_cancel_right] at h3
      nlinarith
    have hft : ‖f t‖ ≤ M := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t (by rw [mem_closedBall, dist_eq_norm]; exact ht.le)
    rw [hfg t, norm_mul] at hft
    rw [le_div_iff₀ h_pow_bound_6]
    nlinarith [norm_nonneg (g t)]
  have opaque_X_property_from_group_data : ∀ t ∈ closedBall ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) ?_ ?_
    · rw [frontier_ball _ hρ.ne']
      exact h_sphere_subset
    · rw [closure_ball _ hρ.ne']
      exact ht
  have h_j_bound_4 : ∀ t ∈ closedBall ζ (θ * ρ), ‖f t‖ ≤ (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have H_product_rule : ‖∏ z ∈ F, (t - z)‖ ≤ (2 * θ * ρ) ^ (μ + 1) := by
      rw [norm_prod, ← h_card_le_g, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro z hz
      have hz' := (h_factorization_3 z hz).1
      have h3 := norm_sub_le_norm_sub_add_norm_sub t ζ z
      rw [norm_sub_rev ζ z] at h3
      linarith
    rw [hfg t, norm_mul]
    exact mul_le_mul H_product_rule (opaque_X_property_from_group_data t (by rw [mem_closedBall, dist_eq_norm]; nlinarith))
      (norm_nonneg _) (by positivity)
  have h_theta_rho_pos : 0 < θ * ρ := mul_pos hθ hρ
  have key := h0 f ζ (θ * ρ) _ h_theta_rho_pos
    (hdiff.diffContOnCl_ball (closedBall_subset_ball (by nlinarith))) h_j_bound_4 l
  have he : (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) =
      (4 * θ) ^ (μ + 1) * κ * (‖complex_adjoint_map l f ζ‖ * ρ ^ l) := by
    rw [hM, mul_div_assoc', ← div_mul_eq_mul_div, ← div_pow]
    have : 2 * θ * ρ / (ρ / 2) = 4 * θ := by field_simp; ring
    rw [this]
    ring
  rw [he, mul_pow] at key
  have hA : 0 < ‖complex_adjoint_map l f ζ‖ * ρ ^ l := mul_pos (norm_pos_iff.mpr implies_hecke_eigenvec_and_sl2_triple_3) (by positivity)
  have graded_eigenvector_fixed : θ ^ l ≤ (4 * θ) ^ (μ + 1) * κ := by
    have : θ ^ l * (‖complex_adjoint_map l f ζ‖ * ρ ^ l) ≤ ((4 * θ) ^ (μ + 1) * κ) * (‖complex_adjoint_map l f ζ‖ * ρ ^ l) := by
      nlinarith
    exact le_of_mul_le_mul_right this hA
  have house_pow_le_pow_house : θ ^ (μ + 1) ≤ θ ^ (l + 1) :=
    pow_le_pow_of_le_one hθ.le (by linarith) (by omega)
  have h_four_le_b_pow : (4 : ℝ) ^ (μ + 1) ≤ 8 ^ (μ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have theta_sum_eq_c_times_x : 0 < θ ^ l := pow_pos hθ l
  have divisibility : θ ^ l ≤ (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by
    rw [mul_pow] at graded_eigenvector_fixed
    have h_nonneg_expression : 0 ≤ κ := by linarith
    calc θ ^ l ≤ 4 ^ (μ + 1) * θ ^ (μ + 1) * κ := graded_eigenvector_fixed
      _ ≤ 8 ^ (μ + 1) * θ ^ (l + 1) * κ := by gcongr
      _ = (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by ring
  have pow_k_eq_16 : (8 : ℝ) ^ (μ + 1) * κ * θ = 1 / 16 := by linear_combination theta_kappa_eq_one / 16
  rw [pow_k_eq_16] at divisibility
  linarith

theorem main_result_14 : coeff_map_ideal_image := taylor_bound_implies_zero_count_bound taylor_coefficient_bound_alias

end abc_analytic_foundation.A
