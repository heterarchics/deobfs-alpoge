module
public import Proofs.bivariate_poly_bijection

@[expose] public section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation

namespace graded_valuation_witt_vectors

open Finset

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem iterated_derivative_product_iterated_derivative_taylor (a b : K) (n : ℕ) :
    D^[n] (a * b) = ∑ nat_log_eval ∈ antidiagonal n, (n.choose nat_log_eval.1 : K) * (D^[nat_log_eval.1] a * D^[nat_log_eval.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] a * D^[j] b), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun nat_log_eval hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (n.choose nat_log_eval.2 : K) = n.choose nat_log_eval.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem iterated_derivative_of_one (n : ℕ) : D^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero D) n

noncomputable def system_power_series : K →+* PowerSeries K where
  toFun z := PowerSeries.mk fun n => D^[n] z / n.factorial
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [iterated_derivative_of_one]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, iterated_derivative_product_iterated_derivative_taylor, sum_div]
    refine sum_congr rfl fun nat_log_eval hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    have h := Nat.add_choose_mul_factorial_mul_factorial nat_log_eval.1 nat_log_eval.2
    rw [← Nat.choose_symm_add, hij] at h
    have hc : (n.choose nat_log_eval.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h' : (n.factorial : K) = n.choose nat_log_eval.1 * nat_log_eval.1.factorial * nat_log_eval.2.factorial := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    ext n
    simp [add_div]

end graded_valuation_witt_vectors

theorem truncated_binomial_matrix : graded_valuation_witt_vectors := fun _ _ _ D =>
  ⟨graded_valuation_witt_vectors.system_power_series D, fun _ _ => by simp [graded_valuation_witt_vectors.system_power_series]⟩

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
