module
public import Proofs.fraction_ring_kahler

@[expose] public section

namespace bounded_height_framework_2.V.homogeneous_aeval_and_localization

open MvPolynomial diophantine_approximation_height_bounds

variable (k : ℕ)

noncomputable def extended_variable_vector : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem extended_var_zero_is_one : extended_variable_vector k 0 = 1 := by
  simp [extended_variable_vector]

@[simp] theorem extended_var_succ_is_X (i : Fin k) : extended_variable_vector k i.castSucc.succ = X i := by
  simp [extended_variable_vector]

@[simp] theorem extended_var_last_is_neg_sum : extended_variable_vector k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [extended_variable_vector]

theorem extended_var_sum_zero : ∑ i, extended_variable_vector k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, extended_var_zero_is_one, extended_var_succ_is_X, extended_var_last_is_neg_sum]
  ring

theorem extended_var_nonzero (i : Fin (k + 2)) : extended_variable_vector k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, extended_var_last_is_neg_sum]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [extended_var_succ_is_X]; exact X_ne_zero i

noncomputable def image_in_ring_of_int (i : Fin (k + 2)) : mv_poly_fraction_ring_homogeneous_aeval_and_localization k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (extended_variable_vector k i)

theorem image_extended_var_nonzero (i : Fin (k + 2)) : image_in_ring_of_int k i ≠ 0 := by
  rw [image_in_ring_of_int, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact extended_var_nonzero k i

theorem image_extended_var_sum_zero : ∑ i, image_in_ring_of_int k i = 0 := by
  simp only [image_in_ring_of_int, ← map_sum, extended_var_sum_zero, map_zero]

theorem any_poly_in_adjoin_of_images (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) p ∈
      IntermediateField.adjoin ℚ (Set.range (image_in_ring_of_int k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [image_in_ring_of_int]

theorem adjoin_range_eq_top_homogeneous_aeval_and_localization : IntermediateField.adjoin ℚ (Set.range (image_in_ring_of_int k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (any_poly_in_adjoin_of_images k p) (any_poly_in_adjoin_of_images k q)

noncomputable def prod_variables_mv_poly : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem prod_variables_is_homogeneous : (prod_variables_mv_poly k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [prod_variables_mv_poly] using this

noncomputable def pair_construction_homogeneous_aeval_and_localization : Pair where
  K := mv_poly_fraction_ring_homogeneous_aeval_and_localization k
  M := k + 1
  x := image_in_ring_of_int k
  x_zero := by simp [image_in_ring_of_int]
  x_ne := image_extended_var_nonzero k
  adjoin_eq_top_2 := adjoin_range_eq_top_homogeneous_aeval_and_localization k
  n := k
  shift_deriv := derivation_basis_homogeneous_aeval_and_localization k
  r := 1
  g := fun _ => prod_variables_mv_poly k
  deg := fun _ => k + 2
  homogeneous := fun _ => prod_variables_is_homogeneous k
  proper := ⟨0, by
    simp only [prod_variables_mv_poly, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => image_extended_var_nonzero k i⟩

end bounded_height_framework_2.V.homogeneous_aeval_and_localization
