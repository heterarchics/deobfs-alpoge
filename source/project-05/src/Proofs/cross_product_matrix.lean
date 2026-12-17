module
public import Proofs.cross_ratio_equivalence

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open Matrix

namespace matrix_from_triple

variable {F : Type} [Field F]

def matrix_from_triple_2 (a b c : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![differential_resultant_numerator a b * c 0, differential_resultant_numerator b c * a 0; differential_resultant_numerator a b * c 1, differential_resultant_numerator b c * a 1]

theorem matrix_from_triple_det (a b c : Fin 2 → F) :
    (matrix_from_triple_2 a b c).det = -(differential_resultant_numerator a b * differential_resultant_numerator b c * differential_resultant_numerator a c) := by
  simp only [matrix_from_triple_2, Matrix.det_fin_two_of, differential_resultant_numerator]
  ring

theorem matrix_from_triple_mul_e0 (a b c : Fin 2 → F) :
    matrix_from_triple_2 a b c *ᵥ ![1, 0] = differential_resultant_numerator a b • c := by
  ext i
  fin_cases i <;> simp [matrix_from_triple_2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrix_from_triple_mul_e1 (a b c : Fin 2 → F) :
    matrix_from_triple_2 a b c *ᵥ ![0, 1] = differential_resultant_numerator b c • a := by
  ext i
  fin_cases i <;> simp [matrix_from_triple_2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrix_from_triple_mul_ones (a b c : Fin 2 → F) :
    matrix_from_triple_2 a b c *ᵥ ![1, 1] = differential_resultant_numerator a c • b := by
  ext i
  fin_cases i <;> simp [matrix_from_triple_2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, differential_resultant_numerator] <;> ring

theorem gl_inverse_mul_vec (P : GL (Fin 2) F) (v : Fin 2 → F) :
    ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((P : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end matrix_from_triple

open matrix_from_triple in
theorem existence_equiv_instance : matrix_from_triple := by
  intro twisted_period_equiv diophantine_approximation_property_main_result h_nonneg_invariance F _ δ f a b c ha hb hc hab hac hbc
  have det_bound_divisibility : (matrix_from_triple_2 a b c).det ≠ 0 := by
    rw [matrix_from_triple_det]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hab hbc) hac)
  set P : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (matrix_from_triple_2 a b c) det_bound_divisibility
  have cardinality_bound : (P : Matrix (Fin 2) (Fin 2) F) = matrix_from_triple_2 a b c := rfl
  obtain ⟨g, hg⟩ := twisted_period_equiv F δ f P⁻¹
  have key : ∀ (v x : Fin 2 → F) (s : F), s ≠ 0 → matrix_from_triple_2 a b c *ᵥ v = s • x → f.has_degenerate_orbit x →
      g.has_degenerate_orbit v := by
    intro v x s hs boolean_component_weight hx
    have h := (diophantine_approximation_property_main_result F δ f g P⁻¹ hg (s • x)).2 ((h_nonneg_invariance F δ f s x hs).2 hx)
    rwa [← boolean_component_weight, ← cardinality_bound, gl_inverse_mul_vec] at h
  exact ⟨g, P⁻¹, hg, key _ a _ hbc (matrix_from_triple_mul_e1 a b c) ha,
    key _ b _ hac (matrix_from_triple_mul_ones a b c) hb, key _ c _ hab (matrix_from_triple_mul_e0 a b c) hc⟩

end bounded_height_framework.height_conjectures_and_cross_ratio
