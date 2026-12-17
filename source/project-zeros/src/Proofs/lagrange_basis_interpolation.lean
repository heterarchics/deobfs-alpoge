module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace entropy_decomposition_determinant.lagrange_interp_polynomials

def slope_at_prime {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem fin_to_rat_injective {N : ℕ} : Function.Injective (slope_at_prime (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def lagrange_basis_polynomial_lagrange_interp_polynomials {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ slope_at_prime j

theorem dual_basis_evaluation_lagrange_interp_polynomials {N : ℕ} (j k : Fin N) : (lagrange_basis_polynomial_lagrange_interp_polynomials j).eval (slope_at_prime k) = if j = k then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self fin_to_rat_injective.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne h (mem_univ k)

theorem lagrange_basis_nat_degree_bound {N : ℕ} (j : Fin N) : (lagrange_basis_polynomial_lagrange_interp_polynomials j).natDegree ≤ N := by
  rw [lagrange_basis_polynomial_lagrange_interp_polynomials, Lagrange.natDegree_basis fin_to_rat_injective.injOn (mem_univ j)]
  simp

theorem coeff_interpolation_formula {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (lagrange_basis_polynomial_lagrange_interp_polynomials ρ).coeff k * p.eval (slope_at_prime ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate fin_to_rat_injective.injOn hd]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun ρ _ => (coeff_C_mul _).trans (mul_comm _ _)

theorem orthogonality_of_basis_coeffs {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (lagrange_basis_polynomial_lagrange_interp_polynomials ρ).coeff k * slope_at_prime ρ ^ m = if k = m then 1 else 0 := by
  simpa [coeff_X_pow] using
    (coeff_interpolation_formula (X ^ m : ℚ[X]) (by rwa [natDegree_X_pow]) k).symm

theorem linear_inequality_cancel_lagrange_interp_polynomials {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hab))] at hn
  nlinarith [h n]

theorem asymptotic_inequality_deduction {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  have h_cast_nonneg_3 : 0 ≤ G * D := mul_nonneg hG D.cast_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, h_shifted_bound⟩ : ∃ δ > 0, G * D * δ ≤ η :=
    ⟨η / (G * D + 1), div_pos hη (by linarith), by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith⟩
  have key : ∀ n : ℕ, n * a ≤ n * (b + G * D * δ) + G * (δ - Real.log δ) := by
    intro n
    have hl := Real.log_le_sub_one_of_pos (mul_pos hδ (by positivity : (0 : ℝ) < D * n + 1))
    rw [Real.log_mul hδ.ne' (by positivity)] at hl
    nlinarith [h n, mul_le_mul_of_nonneg_left hl hG]
  linarith [linear_inequality_cancel_lagrange_interp_polynomials key]

end entropy_decomposition_determinant.lagrange_interp_polynomials
