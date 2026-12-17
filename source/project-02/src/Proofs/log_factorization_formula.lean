import Proofs.local_height_subadditivity_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski

namespace norm_log_sum_formulas

theorem log_factorization_formula (n : ℕ) :
    Real.log n = ∑ ℓ ∈ measure_minkowski_constructions.ramification_data_hahn_series_order_ramification.support_function_set n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padicValInt_eq_padicValNat_abs (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem log_nat_abs_eq {z : ℤ} (hz : z ≠ 0) : negation_vector z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [negation_vector, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end norm_log_sum_formulas

open norm_log_sum_formulas in
theorem instance_local_height_subadditivity : norm_log_sum_formulas := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have nonvanishing_log_representation : cone_height a = ∑ ℓ ∈ measure_minkowski_constructions.ramification_data_hahn_series_order_ramification.support_function_set (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [cone_height, log_nat_abs_eq hz, log_factorization_formula, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValInt_eq_padicValNat_abs, mul_div_assoc]
  refine ⟨nonvanishing_log_representation, ?_⟩
  rw [adjusted_log_norm, nonvanishing_log_representation]
  by_cases hq : q ∈ measure_minkowski_constructions.ramification_data_hahn_series_order_ramification.support_function_set (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have frame_derivative_formula : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValInt_eq_padicValNat_abs]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, frame_derivative_formula]
    simp

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
