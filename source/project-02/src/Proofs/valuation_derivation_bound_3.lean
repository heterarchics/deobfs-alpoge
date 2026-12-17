import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

private theorem valuation_nsmul_le (w : Valuation F ℝ≥0) (x : F) (n : ℕ) : w (n • x) ≤ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (w.map_add _ _).trans (max_le ih le_rfl)

private theorem derivation_algebraMap_pow_le (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (coordinate_satisfies_H : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (h_aeval_eq_submodule : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (c : Ω) (k : ℕ) :
    w (a (algebraMap Ω F c * z ^ k)) ≤ b c := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [w.map_mul, h_aeval_eq_submodule]
    calc b c * w (k • (z ^ (k - 1) * a z)) ≤ b c * w (z ^ (k - 1) * a z) :=
          by gcongr; exact valuation_nsmul_le w _ k
      _ ≤ b c * 1 := by
          gcongr
          rw [w.map_mul, w.map_pow, coordinate_satisfies_H, one_pow, one_mul]
          exact hz
      _ = b c := mul_one _
  · rw [w.map_mul, w.map_pow, coordinate_satisfies_H, one_pow, one_mul]
    exact hc c

private theorem derivation_aeval_bound (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (coordinate_satisfies_H : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (h_aeval_eq_submodule : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (p : Polynomial Ω) :
    w (a (aeval z p)) ≤ gauss_valuation_poly b p := by
  rw [aeval_eq_sum_range, map_sum]
  refine w.map_sum_le fun k _ => ?_
  rw [Algebra.smul_def]
  refine (derivation_algebraMap_pow_le b w z a coordinate_satisfies_H hc h_aeval_eq_submodule hz _ k).trans ?_
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    exact zero_le

theorem valuation_ring_derivation_submodule_bound : valuation_ring_implication_e := by
  intro _ all_evals_vanish L Ω F _ _ _ _ _ b hb w z a hG hc hz r
  have h_aeval_eq_submodule : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hG c).1
  have coordinate_satisfies_H : w z = 1 := by simpa using (hG 0).2
  obtain ⟨homogeneous_form_eval_diophantine_approximation_main_2, -, hfr⟩ := all_evals_vanish L Ω F b hb w z hG
  obtain ⟨p, q, hq, hpq⟩ := hfr Unit fun _ => r
  obtain ⟨hwr, hrq⟩ := hpq ()
  have hwq : w (aeval z q) = 1 := (homogeneous_form_eval_diophantine_approximation_main_2 q).trans hq
  have hD := congrArg a hrq
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hsplit : aeval z q * a (r : F) = a (aeval z (p ())) - (r : F) * a (aeval z q) := by
    rw [← hD]; ring
  have hle : w (aeval z q * a (r : F)) ≤ w (r : F) := by
    rw [hsplit]
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [hwr]
      exact derivation_aeval_bound b w z a coordinate_satisfies_H hc h_aeval_eq_submodule hz (p ())
    · rw [w.map_mul]
      calc w (r : F) * w (a (aeval z q)) ≤ w (r : F) * gauss_valuation_poly b q :=
            by gcongr; exact derivation_aeval_bound b w z a coordinate_satisfies_H hc h_aeval_eq_submodule hz q
        _ = w (r : F) := by rw [hq, mul_one]
  rwa [w.map_mul, hwq, one_mul] at hle

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
