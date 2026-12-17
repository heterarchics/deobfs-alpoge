import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open MvPolynomial Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem
open Fintype (card)

namespace height_sum_bound

private lemma sum_log_height_bound_height_sum_bound_2 (γ : Type) [Fintype γ] (y : γ → ℚ) (J : ℝ)
    (hy : ∀ k, logHeight₁ (y k) ≤ 2 * J) (left_kernel_of_one_minus_eps : 1 ≤ J) :
    1 + ∑ k, logHeight₁ (y k) ≤ (1 + 2 * card γ) * J := by
  have hs : ∑ k, logHeight₁ (y k) ≤ ∑ _k : γ, 2 * J := Finset.sum_le_sum fun k _ => hy k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  nlinarith

end height_sum_bound

open height_sum_bound in
theorem height_sum_bound_restated : height_sum_bound := by
  intro hP γ _ N g A τ y J hτ hy left_kernel_of_one_minus_eps hN hA
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := le_trans zero_le_one left_kernel_of_one_minus_eps
  have log_height_bound_2 : ∀ l, logHeight₁ (aeval y (τ l)) ≤ (g * (1 + 2 * card γ) : ℝ) * J := fun l => by
    have h1 := hP γ g (τ l) y (hτ l)
    have h2 := sum_log_height_bound_height_sum_bound_2 γ y J hy left_kernel_of_one_minus_eps
    calc logHeight₁ (aeval y (τ l)) ≤ g * (1 + ∑ k, logHeight₁ (y k)) := h1
      _ ≤ g * ((1 + 2 * card γ) * J) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg g)
      _ = (g * (1 + 2 * card γ) : ℝ) * J := by ring
  have hsum : ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
    calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ ∑ _l : Fin N, (g * (1 + 2 * card γ) : ℝ) * J :=
          Finset.sum_le_sum fun l _ => log_height_bound_2 l
      _ = N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_norm_convergence : (N * (g * (1 + 2 * card γ)) : ℝ) ≤ A := by
    have : N * (g * (1 + 2 * card γ)) ≤ A :=
      le_trans (Nat.mul_le_mul_right _ hN) (by rw [← mul_assoc]; exact hA)
    exact_mod_cast this
  calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := hsum
    _ = (N * (g * (1 + 2 * card γ)) : ℝ) * J := by ring
    _ ≤ A * J := mul_le_mul_of_nonneg_right h_norm_convergence j_squared_eq_neg_one

end bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
