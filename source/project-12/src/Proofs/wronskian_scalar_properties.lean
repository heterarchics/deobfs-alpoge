import Proofs.eighth_power_conjecture_variants

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem div_fourth_coord (a : Fin 4 → F) (h : a 3 ≠ 0) (i j : Fin 4) :
    pairwise_wronskian D (fun k => a k / a 3) i j = pairwise_wronskian D a i j / a 3 ^ 2 := by
  simp only [pairwise_wronskian, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem predicate_preserved_under_div_fourth {a : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D a) : valuation_family_main_theorem.sub_equiv_inductive D (fun k => a k / a 3) := by
  have h3 := s.ne 3
  refine ⟨?_, fun i => div_ne_zero (s.ne i) h3, ?_, fun i j hij => ?_⟩
  · simp only [div_pow]
    rw [← add_div, ← add_div, s.eq]
  · obtain ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩ := s.off
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_pow]; intro e; exact one_le_I1 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; intro e; exact three_le_two_pow_I1 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; rw [← add_div]; exact div_ne_zero one_le_Co_choice_cardinality_bounds_2 (pow_ne_zero _ h3)
  · rw [div_fourth_coord a h3]; exact div_ne_zero (s.coprime_quadruple_derivative_nonzero i j hij) (pow_ne_zero _ h3)

theorem scalar_mult_valuation_derivation_core (a : Fin 4 → F) (z : K) (c : Fin 4 → K) (i j : Fin 4) :
    pairwise_wronskian D (fun k => algebraMap K F (c k) * a k) i j = algebraMap K F (c i * c j) * pairwise_wronskian D a i j := by
  simp only [pairwise_wronskian, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_mul]
  ring

end
end bounded_height_framework.valuation_derivation_core
