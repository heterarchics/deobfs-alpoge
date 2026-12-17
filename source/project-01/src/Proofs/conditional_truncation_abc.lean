import Mathlib
import Proofs.abc_approximation_bounds
import Proofs.taylor_remainder_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_counting_estimates

open Metric

noncomputable section

open Classical in
def conditional_truncation {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) : K → ℂ :=
  fun α => if P α then complex_adjoint_map l (fun z => g z α) ζ else 0

theorem conditional_truncation_pos {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) (α : K) (h : P α) :
    conditional_truncation g P l ζ α = complex_adjoint_map l (fun z => g z α) ζ := by
  simp [conditional_truncation, h]

theorem conditional_truncation_neg {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) (α : K)
    (h : ¬ P α) : conditional_truncation g P l ζ α = 0 := by
  simp [conditional_truncation, h]

theorem exp_mul_log_eq_pow (n : ℕ) {d : ℝ} (hd : 0 < d) :
    Real.exp (((n : ℤ) : ℝ) * Real.log d) = d ^ n := by
  rw [Int.cast_natCast, Real.exp_nat_mul, Real.exp_log hd]

theorem bound_via_eta (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : root_element μ κ ≤ 1 / (16 * κ) := by
  unfold root_element
  have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem sig_pos (μ : ℕ) : 0 < sig μ := by
  unfold sig
  positivity

theorem sig_at_most_half (μ : ℕ) : sig μ ≤ 1 / 2 := by
  unfold sig
  have h1 : (1 : ℝ) ≤ (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) μ; linarith)
  have h2 := inv_le_one_of_one_le₀ h1
  linarith

theorem taylor_approximation_error_bound_abc_counting_estimates {K : Type} [Fintype K] (g : ℂ → K → ℂ) (P : K → Prop) (μ : ℕ) (κ ρ L η : ℝ)
    (ζ u : ℂ) (k : Fin (μ + 1)) (hρ : 0 < ρ) (hη : 0 < η) (hL : 1 ≤ L)
    (hLμ : (μ : ℝ) ≤ L * (η / 2)) (moller_character_formula : 0 < ‖u - ζ‖) (h_norm_bound_22 : ‖u - ζ‖ ≤ ρ / 2)
    (h_cond_4 : 4 * κ * ‖u - ζ‖ ≤ η * ρ) (hκ : 1 ≤ κ)
    (rank_bound_inequality_2 : ∀ α, P α → rank_bound_inequality μ κ ρ (fun z => g z α) ζ) (hz : ∀ α, ¬ P α → g u α = 0)
    (hdom : ∀ l : Fin (μ + 1), l ≠ k →
      L * ‖conditional_truncation g P l ζ‖ * ‖u - ζ‖ ^ (l : ℕ) ≤ ‖conditional_truncation g P k ζ‖ * ‖u - ζ‖ ^ (k : ℕ)) :
    ‖g u - (u - ζ) ^ (k : ℕ) • conditional_truncation g P k ζ‖ ≤ η * (‖conditional_truncation g P k ζ‖ * ‖u - ζ‖ ^ (k : ℕ)) := by
  set d := ‖u - ζ‖ with hd
  set T : ℕ → K → ℂ := fun l => conditional_truncation g P l ζ with hT
  set B := ‖T k‖ * d ^ (k : ℕ) with hB
  have hB0 : 0 ≤ B := by positivity
  have l_pos : 0 < L := by linarith
  have hle : ∀ l : Fin (μ + 1), l ≠ k → ‖T l‖ * d ^ (l : ℕ) ≤ B / L := by
    intro l hl
    rw [le_div_iff₀ l_pos]
    linarith [hdom l hl]
  have hmax : ∀ l : Fin (μ + 1), ‖T l‖ * d ^ (l : ℕ) ≤ B := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have := hdom l hl
      have h0 : 0 ≤ ‖T l‖ * d ^ (l : ℕ) := by positivity
      nlinarith
  have hfac : 2 * κ * (d / ρ) ≤ η / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hρ]
    linarith
  have h_p_divides : ∀ α, ‖g u α - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) * T j α‖ ≤ η / 2 * B := by
    intro α
    by_cases hP : P α
    · obtain ⟨l, hl, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := truncated_taylor_error_alias μ κ ρ (fun z => g z α) ζ hρ (rank_bound_inequality_2 α hP) u h_norm_bound_22
      have hsum : ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) * T j α =
          ∑ j ∈ Finset.range (μ + 1), complex_adjoint_map j (fun z => g z α) ζ * (u - ζ) ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => complex_adjoint_map j (fun z => g z α) ζ * (u - ζ) ^ j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT]
        simp only
        rw [conditional_truncation_pos g P j ζ α hP, mul_comm]
      rw [hsum]
      have h_u_exists : ‖complex_adjoint_map l (fun z => g z α) ζ‖ ≤ ‖T l‖ := by
        rw [hT]
        simp only
        rw [← conditional_truncation_pos g P l ζ α hP]
        exact norm_le_pi_norm (conditional_truncation g P l ζ) α
      have hm := hmax ⟨l, Nat.lt_succ_of_le hl⟩
      simp only at hm
      have h_nonneg_expression : 0 ≤ 2 * κ * (d / ρ) := by positivity
      calc _ ≤ 2 * κ * (d / ρ) * (‖complex_adjoint_map l (fun z => g z α) ζ‖ * d ^ l) := homogeneous_poly_eval_bound_galois_valuation_analytic_structure
        _ ≤ 2 * κ * (d / ρ) * B := by
            apply mul_le_mul_of_nonneg_left _ h_nonneg_expression
            exact (mul_le_mul_of_nonneg_right h_u_exists (by positivity)).trans hm
        _ ≤ η / 2 * B := mul_le_mul_of_nonneg_right hfac hB0
    · have h0 : ∀ j : Fin (μ + 1), T j α = 0 := fun j => conditional_truncation_neg g P j ζ α hP
      simp only [h0, mul_zero, Finset.sum_const_zero, sub_zero, hz α hP, norm_zero]
      positivity
  have discrete_gaussian_lattice : ‖g u - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) • T j‖ ≤ η / 2 * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_p_divides α
  have h_prod_bound : ‖∑ j ∈ Finset.univ.erase k, (u - ζ) ^ (j : ℕ) • T j‖ ≤ η / 2 * B := by
    calc _ ≤ ∑ j ∈ Finset.univ.erase k, ‖(u - ζ) ^ (j : ℕ) • T j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, B / L := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_smul, norm_pow, mul_comm]
          exact hle j (Finset.ne_of_mem_erase hj)
      _ = (μ : ℝ) * (B / L) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          simp
      _ ≤ (L * (η / 2)) * (B / L) := mul_le_mul_of_nonneg_right hLμ (by positivity)
      _ = η / 2 * B := by field_simp
  have hsplit : g u - (u - ζ) ^ (k : ℕ) • T k =
      (g u - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) • T j) +
        ∑ j ∈ Finset.univ.erase k, (u - ζ) ^ (j : ℕ) • T j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin (μ + 1) => (u - ζ) ^ (j : ℕ) • T j)
      (Finset.mem_univ k)]
    abel
  calc ‖g u - (u - ζ) ^ (k : ℕ) • T k‖ ≤ η / 2 * B + η / 2 * B := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add discrete_gaussian_lattice h_prod_bound)
    _ = η * B := by ring

end

end abc_analytic_foundation.A.abc_counting_estimates
