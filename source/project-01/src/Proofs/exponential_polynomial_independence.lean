import Mathlib
import Proofs.abc_approximation_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_exponential_polynomial

open Complex Metric Polynomial

theorem add_mul_single_index_vector_analyticity (u v : ℂ) : abc_analytic_foundation.e_anticommutation (u + v) = abc_analytic_foundation.e_anticommutation u * abc_analytic_foundation.e_anticommutation v := by
  unfold abc_analytic_foundation.e_anticommutation
  rw [mul_add, Complex.exp_add]

theorem exp_nat_mul_abc_exponential_polynomial (k : ℕ) (v : ℂ) : abc_analytic_foundation.e_anticommutation ((k : ℂ) * v) = abc_analytic_foundation.e_anticommutation v ^ k := by
  unfold abc_analytic_foundation.e_anticommutation
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem exp_add_nat (u : ℂ) (m : ℕ) : abc_analytic_foundation.e_anticommutation (u + m) = abc_analytic_foundation.e_anticommutation u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, abc_analytic_foundation.q_param_periodicity, ih]

theorem mobius_in_unit_ball {u : ℂ} (hu : u ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation) : abc_analytic_foundation.e_anticommutation u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, abc_analytic_foundation.q_param_norm_formula]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem exp_differentiable : Differentiable ℂ abc_analytic_foundation.e_anticommutation := by
  unfold abc_analytic_foundation.e_anticommutation
  fun_prop

theorem exp_image_infinite : (Set.range (fun m : ℕ => abc_analytic_foundation.e_anticommutation (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [abc_analytic_foundation.q_param_norm_formula] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem polynomial_vanishing_on_infinite_set {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have aeval_homogeneous_scaling_independence_valuation : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, aeval_homogeneous_scaling_independence_valuation]
      exact h z hz)
  intro i
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · simp

end abc_analytic_foundation.A.abc_exponential_polynomial

namespace abc_analytic_foundation.A

open abc_analytic_foundation.A.abc_exponential_polynomial

theorem polynomial_independence_on_upper_half_plane : abc_analytic_foundation.A.polynomial_independence_on_set := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine polynomial_vanishing_on_infinite_set (fun i => φ i (abc_analytic_foundation.e_anticommutation u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [exp_add_nat] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end abc_analytic_foundation.A
