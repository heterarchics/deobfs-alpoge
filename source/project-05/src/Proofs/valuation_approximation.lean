module
public import Mathlib

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation

open Polynomial IntermediateField

namespace transcendental_evaluation_and_approximation

namespace aeval_valuation_expansion

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds (hK : ∀ c : K, algebraMap K Ω c ∈ O) {t : Ω} (ht : t ∈ O) (p : K[X]) :
    aeval t p ∈ O := by
  rw [aeval_eq_sum_range]
  refine O.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK _) (pow_mem ht _)

theorem aeval_aeval_expansion_aeval_valuation_expansion (t w : Ω) (R : K[X][X]) :
    aevalAeval t w R = ∑ i ∈ R.support, aeval t (R.coeff i) * w ^ i := by
  conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
  simp [map_sum]

theorem aeval_map_eval_zero_expansion (w : Ω) (R : K[X][X]) :
    aeval w (R.map (evalRingHom 0)) =
      ∑ i ∈ R.support, algebraMap K Ω ((R.coeff i).eval 0) * w ^ i := by
  conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
  simp [Polynomial.map_sum, map_sum]

theorem map_eval_zero_nonzero {R : K[X][X]} (hR : ¬ C X ∣ R) : R.map (evalRingHom 0) ≠ 0 := by
  intro h
  apply hR
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  have := congrArg (fun p => p.coeff i) h
  simpa using this

theorem valuation_difference_bound_aeval_valuation_expansion (hK : ∀ c : K, algebraMap K Ω c ∈ O) {t w : Ω}
    (ht : O.valuation t < 1) (hw : w ∈ O) (R : K[X][X]) :
    O.valuation (aevalAeval t w R - aeval w (R.map (evalRingHom 0))) < 1 := by
  have t_in_o : t ∈ O := (O.valuation_le_one_iff t).mp ht.le
  rw [aeval_aeval_expansion_aeval_valuation_expansion, aeval_map_eval_zero_expansion, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := R.coeff i)
  have key : aeval t (R.coeff i) - algebraMap K Ω ((R.coeff i).eval 0) = t * aeval t r := by
    rw [← coeff_zero_eq_eval_zero, ← aeval_C, ← map_sub, hr, map_mul, aeval_X]
  rw [← sub_mul, key, mul_assoc, map_mul]
  have hy : aeval t r * w ^ i ∈ O := mul_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds O hK t_in_o r) (pow_mem hw i)
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hy)).trans_lt ht

end aeval_valuation_expansion

theorem approx_root_algebraic {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hK : ∀ c : K, algebraMap K Ω c ∈ O) (t w : Ω) (ht : O.valuation t < 1)
    (hw : w ∈ O) (R : K[X][X]) (hR : ¬ C X ∣ R) (h : aevalAeval t w R = 0) :
    ∃ γ : Ω, IsAlgebraic K γ ∧ O.valuation (w - γ) < 1 := by
  set P := R.map (evalRingHom 0)
  have hP : P ≠ 0 := aeval_valuation_expansion.map_eval_zero_nonzero hR
  have complex_sign_to_zmod2 : O.valuation (aeval w P) < 1 := by
    have := aeval_valuation_expansion.valuation_difference_bound_aeval_valuation_expansion O hK ht hw R
    rwa [h, zero_sub, Valuation.map_neg] at this
  set Q := P.map (algebraMap K Ω) with q_zero_eq
  have hQ : Q ≠ 0 := Polynomial.map_ne_zero hP
  have hsplit : C Q.leadingCoeff * (Q.roots.map fun γ => X - C γ).prod = Q :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlc : Q.leadingCoeff = algebraMap K Ω P.leadingCoeff := leadingCoeff_map _
  have lead_coeff_ne_zero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have heval : aeval w P = algebraMap K Ω P.leadingCoeff * (Q.roots.map fun γ => w - γ).prod := by
    rw [← eval_map_algebraMap, ← q_zero_eq, ← hlc]
    conv_lhs => rw [← hsplit]
    simp [eval_multiset_prod]
  have H_product_rule : O.valuation (Q.roots.map fun γ => w - γ).prod < 1 := by
    have hinv : algebraMap K Ω P.leadingCoeff⁻¹ ∈ O := hK _
    have e : (Q.roots.map fun γ => w - γ).prod =
        algebraMap K Ω P.leadingCoeff⁻¹ * aeval w P := by
      rw [heval, ← mul_assoc, ← map_mul, inv_mul_cancel₀ lead_coeff_ne_zero, map_one, one_mul]
    rw [e, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hinv)).trans_lt complex_sign_to_zmod2
  by_contra hcon
  push Not at hcon
  refine H_product_rule.not_ge ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine Multiset.one_le_prod_of_one_le fun x hx => ?_
  obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx
  refine hcon γ ?_
  refine ⟨P, hP, ?_⟩
  have := (mem_roots hQ).mp hγ
  rwa [IsRoot, q_zero_eq, eval_map_algebraMap] at this

end transcendental_evaluation_and_approximation

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
