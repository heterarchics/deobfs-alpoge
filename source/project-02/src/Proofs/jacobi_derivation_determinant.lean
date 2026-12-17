import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace jacobian_derivation

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

def jacobi_coefficient (f : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) A :=
  (-1) ^ (j : ℕ) * ((Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
    Fin.succ j.succAbove).det

def shift_deriv (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) :=
  ∑ j, jacobi_coefficient f j • pderiv j

theorem scaled_single_component {ι : Type} (s : Finset ι)
    (D : ι → Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A))
    (p : MvPolynomial (Fin (n + 1)) A) : (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem shift_deriv_apply (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    shift_deriv f p = jacobian_determinant_field_extension_valuation f p := by
  rw [jacobian_determinant_field_extension_valuation, Matrix.det_succ_row_zero]
  simp only [shift_deriv, scaled_single_component, Derivation.smul_apply, smul_eq_mul,
    jacobi_coefficient, Matrix.of_apply, Fin.cons_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
      Fin.succ j.succAbove =
      (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) p f i)).submatrix
      Fin.succ j.succAbove := by
    ext i k
    simp [Fin.cons_succ]
  rw [this]
  ring

end jacobian_derivation

theorem jacobian_derivation : implies_scheme_function_field_main_construction_2 := by
  intro _ A B _ _ _ n P
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := A) P.val) :=
    fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  have hK : ∀ y ∈ Ideal.span (Set.range P.relation), MvPolynomial.aeval P.val y = 0 := by
    intro y hy
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val] at hy
    exact hy
  have h_deformation : ∀ x ∈ Ideal.span (Set.range P.relation),
      MvPolynomial.aeval P.val (jacobian_derivation.shift_deriv P.relation x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [jacobian_derivation.shift_deriv_apply, jacobian_determinant_field_extension_valuation,
        Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm]
      · simp
      · ext k
        simp
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add, map_add, ihy, ihz, add_zero]
    | smul a y hy ihy =>
      rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        ihy, hK y hy]
      simp
  have existence_of_differentiable_determinant_function : ∀ x, MvPolynomial.aeval P.val x = 0 →
      MvPolynomial.aeval P.val (jacobian_derivation.shift_deriv P.relation x) = 0 := by
    intro x hx
    refine h_deformation x ?_
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hx
  exact ⟨Derivation.liftOfSurjective hsurj existence_of_differentiable_determinant_function, fun p => by
    rw [Derivation.liftOfSurjective_apply, jacobian_derivation.shift_deriv_apply]⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
