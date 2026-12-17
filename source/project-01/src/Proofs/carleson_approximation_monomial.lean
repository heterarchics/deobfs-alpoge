import Mathlib
import Proofs.monomial_span_vanishing
import Proofs.pigeonhole_log_shift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.carleson_approximation_monomial

open Metric Finset


theorem hensel_derivative_val_one_factorization {κ : Type} [Fintype κ] (m : ℕ) (hm : Fintype.card κ ≤ m) (ch : ℂ → κ → ℂ)
    (hd : DifferentiableOn ℂ ch (ball 0 1)) (hb : ∀ q ∈ ball (0 : ℂ) 1, ‖ch q‖ ≤ 2)
    (h0 : ‖ch 0‖ = 1) (wt : κ → ℝ) (W : ℝ) (hw1 : ∀ α, 1 ≤ wt α) (hz_2 : ∀ α, wt α ≤ W)
    (α0 : κ)
    (hdom : ∀ α, α ≠ α0 → 8 * ((m : ℝ) + 1) * ‖ch 0 α‖ * wt α ≤ ‖ch 0 α0‖ * wt α0)
    (ρ : ℝ) (hρ : ρ ≤ 1 / (80 * ((m : ℝ) + 1) * W)) :
    ∃ ψ : κ → ℂ → ℂ, (∀ α, DifferentiableOn ℂ (ψ α) (ball 0 ρ)) ∧
      (∀ q ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ α q‖ ≤ 1 / 2) ∧
      ∀ q ∈ ball (0 : ℂ) ρ, ∀ Y : κ → ℂ,
        ‖Y α0 - ∑ α, ψ α q * Y α‖ ≤ 2 * ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
  classical
  set m' : ℝ := (m : ℝ) + 1 with hm'
  have h_one_le_4 : 1 ≤ m' := by rw [hm']; have := m.cast_nonneg (α := ℝ); linarith
  have implies_sum_bounds : 1 ≤ W := (hw1 α0).trans (hz_2 α0)
  have w_pos_3 : 0 < W := by linarith
  have rho_cont_diff : ρ ≤ 1 := by
    refine hρ.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball rho_cont_diff
  set M : ℝ := ‖ch 0 α0‖ * wt α0 with hM
  have h_j_bound_4 : ∀ α, α ≠ α0 → ‖ch 0 α‖ * wt α ≤ M / (8 * m') := by
    intro α hα
    rw [le_div_iff₀ (by positivity)]
    have := hdom α hα
    linarith
  have omega1_relation : 0 ≤ M := by rw [hM]; exact mul_nonneg (norm_nonneg _) (by linarith [hw1 α0])
  have hM1 : 1 ≤ M := by
    rw [← h0]
    refine (pi_norm_le_iff_of_nonneg omega1_relation).2 fun α => ?_
    by_cases hα : α = α0
    · subst hα
      rw [hM]
      exact le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
    · have h1 := h_j_bound_4 α hα
      have h2 : ‖ch 0 α‖ ≤ ‖ch 0 α‖ * wt α := le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
      have h3 : M / (8 * m') ≤ M := div_le_self omega1_relation (by nlinarith)
      linarith
  have h_ch_bound : ∀ q ∈ ball (0 : ℂ) 1, ∀ α, ‖ch q α - ch 0 α‖ ≤ 3 * ‖q‖ := by
    intro q hq α
    have hmaps : Set.MapsTo ch (ball (0 : ℂ) 1) (closedBall (ch 0) 3) := by
      intro q' hq'
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hb q' hq'
      have h2 := hb 0 (mem_ball_self one_pos)
      calc ‖ch q' - ch 0‖ ≤ ‖ch q'‖ + ‖ch 0‖ := norm_sub_le _ _
        _ ≤ 3 := by rw [h0]; linarith
    have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hq
    rw [dist_eq_norm, dist_eq_norm, sub_zero, div_one] at hs
    calc ‖ch q α - ch 0 α‖ = ‖(ch q - ch 0) α‖ := by rw [Pi.sub_apply]
      _ ≤ ‖ch q - ch 0‖ := norm_le_pi_norm _ α
      _ ≤ 3 * ‖q‖ := hs
  have h_approx_bound_6 : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α,
      ‖ch q α * (wt α : ℂ) - ch 0 α * (wt α : ℂ)‖ ≤ 1 / (20 * m') := by
    intro q hq α
    have integral_valued_implies_bounded_denominator := hsub hq
    have h_q_norm_lt_rho : ‖q‖ < ρ := by simpa using hq
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
    have h1 := h_ch_bound q integral_valued_implies_bounded_denominator α
    calc ‖ch q α - ch 0 α‖ * wt α ≤ (3 * ‖q‖) * W :=
          mul_le_mul h1 (hz_2 α) (by linarith [hw1 α]) (by positivity)
      _ ≤ (3 * ρ) * W := by gcongr
      _ ≤ (3 * (1 / (80 * m' * W))) * W := by gcongr
      _ = 3 / (80 * m') := by field_simp
      _ ≤ 1 / (20 * m') := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h_det_norm_lower_bound : ∀ q ∈ ball (0 : ℂ) ρ, 19 * M / 20 ≤ ‖ch q α0 * (wt α0 : ℂ)‖ := by
    intro q hq
    have h1 := h_approx_bound_6 q hq α0
    have h2 : ‖ch 0 α0 * (wt α0 : ℂ)‖ = M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α0])]
    have h3 := norm_sub_norm_le (ch 0 α0 * (wt α0 : ℂ)) (ch q α0 * (wt α0 : ℂ))
    rw [norm_sub_rev] at h3
    have h4 : 1 / (20 * m') ≤ M / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have ideal_restriction_norm_bound : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α, α ≠ α0 →
      ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := by
    intro q hq α hα
    have h1 := h_approx_bound_6 q hq α
    have h2 : ‖ch 0 α * (wt α : ℂ)‖ ≤ M / (8 * m') := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
      exact h_j_bound_4 α hα
    have h3 := norm_le_norm_add_norm_sub' (ch q α * (wt α : ℂ)) (ch 0 α * (wt α : ℂ))
    have h4 : 1 / (20 * m') ≤ M / (20 * m') := by gcongr
    have h5 : M / (8 * m') + M / (20 * m') = 7 * M / (40 * m') := by field_simp; ring
    linarith
  have kernel_nonzero : ∀ q ∈ ball (0 : ℂ) ρ, ch q α0 * (wt α0 : ℂ) ≠ 0 := by
    intro q hq h
    have := h_det_norm_lower_bound q hq
    rw [h, norm_zero] at this
    linarith
  refine ⟨fun α q => if α = α0 then 0 else -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)),
    ?_, ?_, ?_⟩
  · intro α
    by_cases hα : α = α0
    · simp only [hα, if_true]; exact differentiableOn_const 0
    · simp only [hα, if_false]
      have hc : ∀ β, DifferentiableOn ℂ (fun q => ch q β * (wt β : ℂ)) (ball 0 ρ) := fun β =>
        ((differentiableOn_pi.1 hd β).mono hsub).mul_const _
      exact ((hc α).neg).div (hc α0) (fun q hq => kernel_nonzero q hq)
  · intro q hq
    have log_height_bound_2 : ∀ α, ‖(if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖ ≤ 1 / (2 * m') := by
      intro α
      by_cases hα : α = α0
      · simp only [hα, if_true, norm_zero]; positivity
      · simp only [hα, if_false]
        rw [norm_div, norm_neg, div_le_iff₀ (by linarith [h_det_norm_lower_bound q hq])]
        have h1 := ideal_restriction_norm_bound q hq α hα
        have h2 := h_det_norm_lower_bound q hq
        calc ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := h1
          _ ≤ 1 / (2 * m') * (19 * M / 20) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          _ ≤ 1 / (2 * m') * ‖ch q α0 * (wt α0 : ℂ)‖ := by gcongr
    calc ∑ α, ‖(if α = α0 then (0 : ℂ) else
          -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖
        ≤ ∑ _α : κ, 1 / (2 * m') := Finset.sum_le_sum fun α _ => log_height_bound_2 α
      _ = Fintype.card κ * (1 / (2 * m')) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ m' * (1 / (2 * m')) := by
          gcongr
          have : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hm
          linarith
      _ = 1 / 2 := by field_simp
  · intro q hq Y
    set d0 := ch q α0 * (wt α0 : ℂ) with moller_character_formula
    have h_d0_ne_zero : d0 ≠ 0 := kernel_nonzero q hq
    have v_le_bound_expr : d0 * (Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α) = ∑ α, ch q α * (wt α : ℂ) * Y α := by
      have h_sum_elim_eq : ∀ α, d0 * ((if α = α0 then (0 : ℂ) else -(ch q α * (wt α : ℂ)) / d0) * Y α)
          = (if α = α0 then d0 * Y α else 0) - ch q α * (wt α : ℂ) * Y α := by
        intro α
        by_cases hα : α = α0
        · subst hα; simp [moller_character_formula]
        · simp only [hα, if_false]; field_simp; ring
      rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (fun α _ => h_sum_elim_eq α),
        Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ α0, if_pos (Finset.mem_univ _)]
      ring
    have hnorm : ‖d0‖ * ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖ = ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
      rw [← norm_mul, v_le_bound_expr]
    have h1 := h_det_norm_lower_bound q hq
    have h2 : (1 : ℝ) / 2 ≤ ‖d0‖ := by rw [← moller_character_formula] at h1; linarith
    set E := ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖
    have h_e_eq_zero : 0 ≤ E := norm_nonneg _
    nlinarith

theorem multiplicative_carleson_approximation_monomial (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (a b : Fin 8 → ℕ) :
    normalized_product_monomial_span_quadratic_relation x lam u (a + b) = normalized_product_monomial_span_quadratic_relation x lam u a * normalized_product_monomial_span_quadratic_relation x lam u b := by
  simp only [normalized_product_monomial_span_quadratic_relation, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem norm_product_power_bound (a : Fin 8 → ℂ) (T : ℝ) (h : ∀ j, ‖a j‖ ≤ T) (β : Fin 8 → ℕ) :
    ‖∏ j, a j ^ β j‖ ≤ T ^ (∑ j, β j) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h j) _

theorem is_unit_of_is_unit_submodule (z δ' m : ℕ) (hz : 3 ≤ z) (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (T η ρ : ℝ)
    (U : Set ℂ) (t : ℂ → ℂ)
    (α0 : (J' : size_m_subsets (z - 1)) → supported_antidiagonal_subtype J'.1 δ') (ψ : (J' : size_m_subsets (z - 1)) → supported_antidiagonal_subtype J'.1 δ' → ℂ → ℂ)
    (h_diff_on_ball_3 : ∀ J' α, DifferentiableOn ℂ (ψ J' α) (ball 0 ρ))
    (h_sum_bound_3 : ∀ J', ∀ w ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ J' α w‖ ≤ 1 / 2)
    (h_psi_alg_map : ∀ J', ∀ u ∈ U, ‖normalized_product_monomial_span_quadratic_relation x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * normalized_product_monomial_span_quadratic_relation x lam u α.1‖ ≤
      2 * m * η * T ^ δ')
    (ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) ρ) (hT : ∀ u ∈ U, 0 ≤ T) (hη : ∀ u ∈ U, 0 ≤ η)
    (hy : ∀ u ∈ U, ∀ β, ‖normalized_product_monomial_span_quadratic_relation x lam u β‖ ≤ T ^ (∑ j, β j)) (D : ℕ) :
    ∀ n' : ℕ, ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 ρ)) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
      ∀ u ∈ U, ‖normalized_product_monomial_span_quadratic_relation x lam u β - ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, φ γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ‖ ≤
        ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D := by
  classical
  have h_r_nonneg : ∀ u ∈ U, ∀ n : ℕ, 0 ≤ ((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D := fun u hu n =>
    mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (hη u hu)))
      (pow_nonneg (hT u hu) _)
  intro n'
  induction n' with
  | zero =>
    intro β hβ
    refine ⟨fun _ _ => 0, fun _ => differentiableOn_const 0, fun w _ => by simp, fun u hu => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero, sub_zero, pow_zero]
    have h1 := hy u hu β
    rw [Finset.Nat.mem_antidiagonalTuple.1 hβ] at h1
    have h2 : 0 ≤ 4 * (m : ℝ) * η * T ^ D :=
      mul_nonneg (mul_nonneg (by positivity) (hη u hu)) (pow_nonneg (hT u hu) _)
    nlinarith
  | succ n ih =>
    intro β hβ
    by_cases h_main_bound_3 : β ∈ GoodValuationFamily (z - 2) δ' D
    · refine ⟨fun γ _ => if γ = β then 1 else 0, fun γ => differentiableOn_const _,
        fun w _ => ?_, fun u hu => ?_⟩
      · have h1 : ∀ γ, ‖(if γ = β then (1 : ℂ) else 0)‖ = if γ = β then (1 : ℝ) else 0 := by
          intro γ; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun γ _ => h1 γ), Finset.sum_ite_eq', if_pos h_main_bound_3]
      · simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq', if_pos h_main_bound_3, sub_self, norm_zero]
        exact h_r_nonneg u hu _
    · have hcard : z - 1 ≤ (Finset.univ.filter (fun j => δ' ≤ β j)).card := by
        simp only [GoodValuationFamily, Finset.mem_filter, not_and, not_le] at h_main_bound_3
        have := h_main_bound_3 hβ
        omega
      obtain ⟨J, h_indep_subset, h_card_bound_29⟩ := Finset.exists_subset_card_eq hcard
      let J' : size_m_subsets (z - 1) := ⟨J, h_card_bound_29⟩
      have sum_eq_delta : ∀ α : supported_antidiagonal_subtype J δ', ∑ j, α.1 j = δ' := fun α =>
        Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
      have hle : ∀ α : supported_antidiagonal_subtype J δ', ∀ j, α.1 j ≤ β j := by
        intro α j
        by_cases hj : j ∈ J
        · have h1 : α.1 j ≤ ∑ i, α.1 i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          have h2 := (Finset.mem_filter.1 (h_indep_subset hj)).2
          have h3 := sum_eq_delta α
          omega
        · rw [(Finset.mem_filter.1 α.2).2 j hj]; exact Nat.zero_le _
      let a0 : Fin 8 → ℕ := (α0 J').1
      let h_gamma_nonneg : Fin 8 → ℕ := fun j => β j - a0 j
      have beta_eq_sum : β = h_gamma_nonneg + a0 := funext fun j => by
        have := hle (α0 J') j
        simp only [Pi.add_apply, h_gamma_nonneg, a0]
        omega
      have h_diag_bound_2 : ∑ j, h_gamma_nonneg j + δ' = D := by
        rw [← sum_eq_delta (α0 J'), ← Finset.sum_add_distrib]
        have h1 : ∀ j, h_gamma_nonneg j + (α0 J').1 j = β j := fun j => by
          have := hle (α0 J') j
          simp only [h_gamma_nonneg, a0]
          omega
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        exact Finset.Nat.mem_antidiagonalTuple.1 hβ
      have hβ' : ∀ α : supported_antidiagonal_subtype J δ', h_gamma_nonneg + α.1 ∈ Finset.Nat.antidiagonalTuple 8 D := by
        intro α
        rw [Finset.Nat.mem_antidiagonalTuple]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, sum_eq_delta]
        exact h_diag_bound_2
      have h_bounded_growth_3 := fun α : supported_antidiagonal_subtype J δ' => ih (h_gamma_nonneg + α.1) (hβ' α)
      choose Φ h_nat_degree_le chosen_prop h_phi_prop using h_bounded_growth_3
      refine ⟨fun γ w => ∑ α : supported_antidiagonal_subtype J δ', ψ J' α w * Φ α γ w, ?_, ?_, ?_⟩
      · intro γ
        exact DifferentiableOn.fun_sum fun α _ => (h_diff_on_ball_3 J' α).mul (h_nat_degree_le α γ)
      · intro w hw
        calc ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, ‖∑ α : supported_antidiagonal_subtype J δ', ψ J' α w * Φ α γ w‖
            ≤ ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, ∑ α : supported_antidiagonal_subtype J δ', ‖ψ J' α w‖ * ‖Φ α γ w‖ :=
              Finset.sum_le_sum fun γ _ => (norm_sum_le _ _).trans
                (le_of_eq (Finset.sum_congr rfl fun α _ => norm_mul _ _))
          _ = ∑ α : supported_antidiagonal_subtype J δ', ‖ψ J' α w‖ * ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, ‖Φ α γ w‖ := by
              rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
          _ ≤ ∑ α : supported_antidiagonal_subtype J δ', ‖ψ J' α w‖ * 1 :=
              Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (chosen_prop α w hw) (norm_nonneg _)
          _ ≤ 1 := by simp only [mul_one]; linarith [h_sum_bound_3 J' w hw]
      · intro u hu
        have hq := ht u hu
        have h_monomial_factorization : normalized_product_monomial_span_quadratic_relation x lam u β = normalized_product_monomial_span_quadratic_relation x lam u h_gamma_nonneg * normalized_product_monomial_span_quadratic_relation x lam u a0 := by
          rw [← multiplicative_carleson_approximation_monomial, ← beta_eq_sum]
        have e1 : ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, (∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * Φ α γ (t u)) *
              normalized_product_monomial_span_quadratic_relation x lam u γ =
            ∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) *
              ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, Φ α γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by ring
        have e2 : ∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * (normalized_product_monomial_span_quadratic_relation x lam u (h_gamma_nonneg + α.1) -
              ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, Φ α γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ) =
            normalized_product_monomial_span_quadratic_relation x lam u h_gamma_nonneg * ∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * normalized_product_monomial_span_quadratic_relation x lam u α.1 -
              ∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) *
                ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, Φ α γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [multiplicative_carleson_approximation_monomial]
          ring
        have fiber_product_construction : normalized_product_monomial_span_quadratic_relation x lam u β - ∑ γ ∈ GoodValuationFamily (z - 2) δ' D,
              (∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * Φ α γ (t u)) * normalized_product_monomial_span_quadratic_relation x lam u γ =
            normalized_product_monomial_span_quadratic_relation x lam u h_gamma_nonneg * (normalized_product_monomial_span_quadratic_relation x lam u a0 -
                ∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * normalized_product_monomial_span_quadratic_relation x lam u α.1) +
              ∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * (normalized_product_monomial_span_quadratic_relation x lam u (h_gamma_nonneg + α.1) -
                ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, Φ α γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ) := by
          rw [e1, e2, h_monomial_factorization]
          ring
        rw [fiber_product_construction]
        have hA : ‖normalized_product_monomial_span_quadratic_relation x lam u h_gamma_nonneg * (normalized_product_monomial_span_quadratic_relation x lam u a0 -
            ∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * normalized_product_monomial_span_quadratic_relation x lam u α.1)‖ ≤
            T ^ (∑ j, h_gamma_nonneg j) * (2 * m * η * T ^ δ') := by
          rw [norm_mul]
          exact mul_le_mul (hy u hu h_gamma_nonneg) (h_psi_alg_map J' u hu) (norm_nonneg _) (pow_nonneg (hT u hu) _)
        have hB : ‖∑ α : supported_antidiagonal_subtype J δ', ψ J' α (t u) * (normalized_product_monomial_span_quadratic_relation x lam u (h_gamma_nonneg + α.1) -
            ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, Φ α γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ)‖ ≤
            1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
          calc _ ≤ ∑ α : supported_antidiagonal_subtype J δ', ‖ψ J' α (t u)‖ * ‖normalized_product_monomial_span_quadratic_relation x lam u (h_gamma_nonneg + α.1) -
                ∑ γ ∈ GoodValuationFamily (z - 2) δ' D, Φ α γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ‖ :=
                (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
            _ ≤ ∑ α : supported_antidiagonal_subtype J δ', ‖ψ J' α (t u)‖ * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                Finset.sum_le_sum fun α _ =>
                  mul_le_mul_of_nonneg_left (h_phi_prop α u hu) (norm_nonneg _)
            _ = (∑ α : supported_antidiagonal_subtype J δ', ‖ψ J' α (t u)‖) * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
                rw [Finset.sum_mul]
            _ ≤ 1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                mul_le_mul_of_nonneg_right (h_sum_bound_3 J' (t u) hq) (h_r_nonneg u hu n)
        have house_pow_le_pow_house : T ^ (∑ j, h_gamma_nonneg j) * T ^ δ' = T ^ D := by rw [← pow_add, h_diag_bound_2]
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ T ^ (∑ j, h_gamma_nonneg j) * (2 * m * η * T ^ δ') +
              1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := add_le_add hA hB
          _ = ((1 / 2 : ℝ) ^ (n + 1) + 4 * m * η) * T ^ D := by
              rw [pow_succ]
              linear_combination (2 * (m : ℝ) * η) * house_pow_le_pow_house

theorem nonempty_index_type (J : Finset (Fin 8)) (left_kernel_of_one_minus_eps : J.Nonempty) (d : ℕ) : Nonempty (supported_antidiagonal_subtype J d) := by
  obtain ⟨j, hj⟩ := left_kernel_of_one_minus_eps
  refine ⟨⟨Pi.single j d, ?_⟩⟩
  simp only [supported_antidiagonal_tuple, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

theorem card_bound_256 (k : ℕ) : Fintype.card (size_m_subsets k) ≤ 256 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem power_inequality_u16c5 (δ' : ℕ) (α : Fin 8 → ℕ) (hα : ∑ j, α j = δ') :
    (ω δ' α : ℝ) ≤ δ' * ((δ' : ℝ) + 1) ^ 7 := by
  have h : ω δ' α ≤ δ' * (δ' + 1) ^ 7 := by
    unfold ω
    rw [← hα, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_right (by omega) (by have := j.isLt; omega)
  exact_mod_cast h

theorem omega_exp_product_identity (δ' : ℕ) (s : ℝ) (α : Fin 8 → ℕ) :
    Real.exp ((ω δ' α : ℝ) * s) = ∏ j : Fin 8, (Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ))) ^ (α j) := by
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  unfold ω
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem monomial_scaling_identity_carleson_approximation_monomial (x : Fin 8 → ℤ) (lam : Fin 8 → ℝ) (is_homogeneous_5 : ∀ j, lam j ≠ 0) (u : ℂ)
    (off_diag_param : ℂ → Fin 8 → ℤ) (hx : off_diag_param u = x) (α : Fin 8 → ℕ) :
    monomial_product_monomial_span_quadratic_relation x α = ((∏ j, lam j ^ α j : ℝ) : ℂ) * normalized_product_monomial_span_quadratic_relation off_diag_param lam u α := by
  unfold monomial_product_monomial_span_quadratic_relation normalized_product_monomial_span_quadratic_relation
  rw [hx, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, ← mul_pow]
  congr 1
  have : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (is_homogeneous_5 j)
  field_simp

end abc_analytic_foundation.H.carleson_approximation_monomial

namespace abc_analytic_foundation.H

open Metric Finset

theorem omega_injectivity_implies_bivariate_height_bound (sym_implies : omega_injectivity) : minimal_prime_bounds := by
  classical
  intro δ' m h_delta_prime_bound
  set P : ℕ := 256 * m ^ 2 with hP
  set L : ℝ := 8 * ((m : ℝ) + 1) with hessian_def
  set S : ℝ := 3 * (P : ℝ) * Real.log L with h_s_def_3
  set W : ℝ := Real.exp (S * ((δ' : ℝ) * ((δ' : ℝ) + 1) ^ 7)) with h_span_2
  have hL : 1 < L := by rw [hessian_def]; have := m.cast_nonneg (α := ℝ); linarith
  have h_log_discr : 0 < Real.log L := Real.log_pos hL
  have hS0 : 0 ≤ S := by rw [h_s_def_3]; positivity
  have implies_sum_bounds : 1 ≤ W := Real.one_le_exp (by positivity)
  have rho_pos : 0 < 1 / (80 * ((m : ℝ) + 1) * W) := by positivity
  refine ⟨Real.exp (S * ((δ' : ℝ) + 1) ^ 7), 1 / (80 * ((m : ℝ) + 1) * W),
    Real.one_le_exp (by positivity), rho_pos, ?_⟩
  intro z x T U c r η t ch hz3 z_upper_bound hm h_prod_ne_zero hrel aeval_gen_zero hr
  obtain ⟨pred_trace, h_pred_trace, h_linear_le_tower, h_pred_trace_4, h_last_component_41⟩ := aeval_gen_zero
  have kernel_nonzero : ∀ J' : size_m_subsets (z - 1), Nonempty (supported_antidiagonal_subtype J'.1 δ') := fun J' =>
    carleson_approximation_monomial.nonempty_index_type J'.1 (by rw [← Finset.card_pos, J'.2]; omega) δ'
  have sum_eq_delta : ∀ (J' : size_m_subsets (z - 1)) (α : supported_antidiagonal_subtype J'.1 δ'), ∑ j, α.1 j = δ' := fun J' α =>
    Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
  have hinj : ∀ J' : size_m_subsets (z - 1),
      Function.Injective (fun α : supported_antidiagonal_subtype J'.1 δ' => ((ω δ' α.1 : ℕ) : ℤ)) := by
    intro J' a b hab
    have h1 : ω δ' a.1 = ω δ' b.1 := Nat.cast_injective (R := ℤ) hab
    have hb : ∀ (α : supported_antidiagonal_subtype J'.1 δ') (j : Fin 8), α.1 j ≤ δ' := fun α j => by
      have h2 := sum_eq_delta J' α
      have h3 := Finset.single_le_sum (f := fun i => α.1 i) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    exact Subtype.ext (sym_implies δ' a.1 b.1 (hb a) (hb b) h1)
  have h_product_factorization : ∑ J' : size_m_subsets (z - 1), Fintype.card (supported_antidiagonal_subtype J'.1 δ') ^ 2 ≤ P := by
    calc ∑ J' : size_m_subsets (z - 1), Fintype.card (supported_antidiagonal_subtype J'.1 δ') ^ 2
        ≤ ∑ _J' : size_m_subsets (z - 1), m ^ 2 := Finset.sum_le_sum fun J' _ => Nat.pow_le_pow_left (hm J') 2
      _ = Fintype.card (size_m_subsets (z - 1)) * m ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; rfl
      _ ≤ 256 * m ^ 2 := Nat.mul_le_mul_right _ (carleson_approximation_monomial.card_bound_256 _)
  obtain ⟨i, perm_avoiding_bound, cone_satisfaction_2⟩ := abc_analytic_foundation.A.pigeonhole_log_shift_existence_holds (size_m_subsets (z - 1)) (fun J' => supported_antidiagonal_subtype J'.1 δ')
    (fun J' α => ‖ch J' 0 α‖) (fun J' α => ((ω δ' α.1 : ℕ) : ℤ)) L P 0
    (fun _ _ => norm_nonneg _) hinj hL h_product_factorization
  set s : ℝ := 0 + 3 * (i : ℝ) * Real.log L with h_sigma_over_sqrt_m
  have hs0 : 0 ≤ s := by rw [h_sigma_over_sqrt_m]; positivity
  have hsS : s ≤ S := by
    rw [h_sigma_over_sqrt_m, h_s_def_3, zero_add]
    have : (i : ℝ) ≤ P := by exact_mod_cast perm_avoiding_bound
    gcongr
  obtain ⟨lam, h_lam_exists⟩ : ∃ f : Fin 8 → ℝ, f = fun j : Fin 8 => Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ)) :=
    ⟨_, rfl⟩
  have sigmoid_lt_one_x : ∀ j, 1 ≤ lam j := fun j => by
    rw [h_lam_exists]; exact Real.one_le_exp (mul_nonneg hs0 (by positivity))
  refine ⟨lam, fun j => ⟨sigmoid_lt_one_x j, ?_⟩, ?_⟩
  · rw [h_lam_exists]
    refine Real.exp_le_exp.2 (mul_le_mul hsS ?_ (by positivity) hS0)
    exact pow_le_pow_right₀ (by linarith [(δ'.cast_nonneg : (0 : ℝ) ≤ δ')])
      (by have := j.isLt; omega)
  obtain ⟨wt, h_exp_function⟩ : ∃ f : (Fin 8 → ℕ) → ℝ, f = fun α => Real.exp ((ω δ' α : ℝ) * s) :=
    ⟨_, rfl⟩
  have h_weight_bound_16 : ∀ α, 1 ≤ wt α := fun α => by
    rw [h_exp_function]; exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have wt_bound_all : ∀ (J' : size_m_subsets (z - 1)) (α : supported_antidiagonal_subtype J'.1 δ'), wt α.1 ≤ W := by
    intro J' α
    rw [h_exp_function]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm S]
    exact mul_le_mul (carleson_approximation_monomial.power_inequality_u16c5 δ' α.1 (sum_eq_delta J' α)) hsS hs0 (by positivity)
  have hxw : ∀ u (α : Fin 8 → ℕ), monomial_product_monomial_span_quadratic_relation (x u) α = (wt α : ℂ) * normalized_product_monomial_span_quadratic_relation x lam u α := by
    intro u α
    rw [carleson_approximation_monomial.monomial_scaling_identity_carleson_approximation_monomial (x u) lam (fun j => by linarith [sigmoid_lt_one_x j]) u x rfl α, h_exp_function]
    simp only
    rw [carleson_approximation_monomial.omega_exp_product_identity δ' s α, h_lam_exists]
  have hg : ∀ J' : size_m_subsets (z - 1), ∃ k : supported_antidiagonal_subtype J'.1 δ', ∀ l, l ≠ k →
      L * ‖ch J' 0 l‖ * Real.exp ((((ω δ' l.1 : ℕ) : ℤ) : ℝ) * s) ≤
        ‖ch J' 0 k‖ * Real.exp ((((ω δ' k.1 : ℕ) : ℤ) : ℝ) * s) := fun J' => cone_satisfaction_2 J'
  choose α0 hα0 using hg
  have hst := fun J' : size_m_subsets (z - 1) => carleson_approximation_monomial.hensel_derivative_val_one_factorization m (hm J') (ch J') (h_pred_trace J') (h_linear_le_tower J')
    (h_pred_trace_4 J') (fun α => wt α.1) W (fun α => h_weight_bound_16 α.1) (wt_bound_all J') (α0 J')
    (fun α hα => by
      have h := hα0 J' α hα
      simp only [Int.cast_natCast] at h
      rw [hessian_def] at h
      rw [h_exp_function]
      exact h)
    _ le_rfl
  choose ψ h_diff_on_ball_3 h_sum_bound_3 h_psi_alg_map using hst
  have ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) (1 / (80 * ((m : ℝ) + 1) * W)) := fun u hu =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt ((pred_trace u hu).trans hr) (half_lt_self rho_pos))
  have hT : ∀ u ∈ U, 0 ≤ T := fun u hu => (abs_nonneg _).trans (h_prod_ne_zero u hu 0)
  have hη : ∀ u ∈ U, 0 ≤ η := by
    intro u hu
    obtain ⟨J, -, left_kernel_of_one_minus_eps⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8)))
      (n := z - 1) (by simp; omega)
    obtain ⟨l, hl⟩ := h_last_component_41 u hu ⟨J, left_kernel_of_one_minus_eps⟩
    exact (norm_nonneg _).trans hl
  have hy : ∀ u ∈ U, ∀ β, ‖normalized_product_monomial_span_quadratic_relation x lam u β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine carleson_approximation_monomial.norm_product_power_bound _ T (fun j => ?_) β
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (by linarith [sigmoid_lt_one_x j])]
    exact (div_le_self (abs_nonneg _) (sigmoid_lt_one_x j)).trans (h_prod_ne_zero u hu j)
  have hxb : ∀ u ∈ U, ∀ β, ‖monomial_product_monomial_span_quadratic_relation (x u) β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine carleson_approximation_monomial.norm_product_power_bound _ T (fun j => ?_) β
    rw [Complex.norm_intCast]
    exact h_prod_ne_zero u hu j
  have subset_property : ∀ (J' : size_m_subsets (z - 1)), ∀ u ∈ U,
      ‖normalized_product_monomial_span_quadratic_relation x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * normalized_product_monomial_span_quadratic_relation x lam u α.1‖ ≤ 2 * m * η * T ^ δ' := by
    intro J' u hu
    have h1 := h_psi_alg_map J' (t u) (ht u hu) (fun α => normalized_product_monomial_span_quadratic_relation x lam u α.1)
    obtain ⟨l, hl⟩ := h_last_component_41 u hu J'
    have h_rel_bound_3 := hrel J' u hu
    have h2 : ∑ α : supported_antidiagonal_subtype J'.1 δ', ch J' (t u) α * (wt α.1 : ℂ) * normalized_product_monomial_span_quadratic_relation x lam u α.1 =
        ∑ α : supported_antidiagonal_subtype J'.1 δ', (ch J' (t u) α - l * c J' u α) * monomial_product_monomial_span_quadratic_relation (x u) α.1 := by
      have h3 : ∑ α : supported_antidiagonal_subtype J'.1 δ', l * c J' u α * monomial_product_monomial_span_quadratic_relation (x u) α.1 = 0 := by
        rw [← mul_zero l, ← h_rel_bound_3, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, h3, sub_zero]
      exact Finset.sum_congr rfl fun α _ => by rw [hxw]; ring
    have h4 : ‖∑ α : supported_antidiagonal_subtype J'.1 δ', (ch J' (t u) α - l * c J' u α) * monomial_product_monomial_span_quadratic_relation (x u) α.1‖ ≤
        m * η * T ^ δ' := by
      calc _ ≤ ∑ α : supported_antidiagonal_subtype J'.1 δ', ‖ch J' (t u) α - l * c J' u α‖ * ‖monomial_product_monomial_span_quadratic_relation (x u) α.1‖ :=
            (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
        _ ≤ ∑ _α : supported_antidiagonal_subtype J'.1 δ', η * T ^ δ' := Finset.sum_le_sum fun α _ => by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (hη u hu)
            · calc ‖ch J' (t u) α - l * c J' u α‖ = ‖(l • c J' u - ch J' (t u)) α‖ := by
                    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_sub_rev]
                _ ≤ ‖l • c J' u - ch J' (t u)‖ := norm_le_pi_norm _ α
                _ ≤ η := hl
            · have h5 := hxb u hu α.1
              rwa [sum_eq_delta J' α] at h5
        _ = Fintype.card (supported_antidiagonal_subtype J'.1 δ') * (η * T ^ δ') := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ m * (η * T ^ δ') := mul_le_mul_of_nonneg_right (by exact_mod_cast hm J')
            (mul_nonneg (hη u hu) (pow_nonneg (hT u hu) _))
        _ = m * η * T ^ δ' := by ring
    rw [h2] at h1
    linarith
  intro D n' β hβ
  exact carleson_approximation_monomial.is_unit_of_is_unit_submodule z δ' m hz3 x lam T η _ U t α0 ψ h_diff_on_ball_3 h_sum_bound_3 subset_property ht hT hη hy D n' β hβ

end abc_analytic_foundation.H
