module
public import Proofs.height_bound_inequalities
public import Proofs.place_max_norm_height
public import Proofs.height_basic_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem polynomial_evaluation_height_bound_holds : polynomial_evaluation_height_bound_height_and_lattice_definitions := by
  intro K _ _ e P hP k
  set x : Fin (e + 1) → ℤ := fun j => k ^ (j : ℕ) with hx
  have hx0 : x ≠ 0 := fun h => by simpa [hx] using congrFun h 0
  have hsum : P.eval (k : K) = ∑ j : Fin (e + 1), P.coeff j * ((x j : ℤ) : K) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [hx, Int.cast_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (k : K) ^ i) (e + 1)).symm
  have derivation_comb_zero : height_with_unity_prepended ![P.eval (k : K)] ≤
      height_with_unity_prepended (fun j : Fin (e + 1) => P.coeff j) + Real.log (((e + 1 : ℕ) : ℝ) * sup_norm_integer_vector x) := by
    rw [hsum]
    exact height_sum_upper_bound_conclusion K (e + 1) _ x hx0
  have hk : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hsup : sup_norm_integer_vector x ≤ (|(k : ℝ)| + 1) ^ e := by
    unfold sup_norm_integer_vector
    refine ciSup_le fun j => ?_
    simp only [hx, Int.cast_pow, abs_pow]
    calc |(k : ℝ)| ^ (j : ℕ) ≤ (|(k : ℝ)| + 1) ^ (j : ℕ) := pow_le_pow_left₀ hk (by linarith) _
      _ ≤ (|(k : ℝ)| + 1) ^ e := pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt)
  have h_sup_eq_one : 1 ≤ sup_norm_integer_vector x := one_le_integer_vector_quantity x hx0
  have nonvanishing_log_representation : Real.log (((e + 1 : ℕ) : ℝ) * sup_norm_integer_vector x) ≤
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1) := by
    have he : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (sup_norm_integer_vector x) ≤ Real.log ((|(k : ℝ)| + 1) ^ e) :=
      Real.log_le_log (by linarith) hsup
    rw [Real.log_pow] at h1
    rw [Real.log_mul he.ne' (by linarith)]
    push_cast
    linarith
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
