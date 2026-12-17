module

public import Proofs.polynomial_reduction_system
import Proofs.primitive_element_bound
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Algebraic

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

private lemma exists_algebraically_independent_subset_gaussian_theta_transformations {L : Type} [Field L] [CharZero L]
    {n : ℕ} (x : Fin n → L) :
    ∃ S : Finset (Fin n), AlgebraicIndepOn ℚ x (S : Set (Fin n)) ∧
      ∀ j, IsAlgebraic (Algebra.adjoin ℚ (x '' (S : Set (Fin n)))) (x j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n))).filter
      fun T : Finset (Fin n) => AlgebraicIndepOn ℚ x (T : Set (Fin n)))
    (Finset.card (α := Fin n)) ⟨∅, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_empty]
      exact algebraicIndependent_empty_type⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  refine ⟨S, hS, fun j => ?_⟩
  by_cases hj : j ∈ S
  · exact isAlgebraic_algebraMap
      (⟨x j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin ℚ (x '' (S : Set (Fin n))))
  · by_contra h
    have h_algebraic_indep_2 : AlgebraicIndepOn ℚ x ((insert j S : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert]
      exact hS.insert h
    have hle := hmax (insert j S) h_algebraic_indep_2
    rw [Finset.card_insert_of_notMem hj] at hle
    omega

private lemma is_algebraic_adjoin_to_intermediate_field {L : Type} [Field L] [CharZero L] {T : Set L}
    {y : L} (hy : IsAlgebraic (Algebra.adjoin ℚ T) y) :
    IsAlgebraic (IntermediateField.adjoin ℚ T) y := by
  let : Algebra (Algebra.adjoin ℚ T) (IntermediateField.adjoin ℚ T) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ T)).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℚ T) (IntermediateField.adjoin ℚ T) L :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  exact hy.extendScalars (Subalgebra.inclusion_injective _)

theorem algebraic_independence_decomposition_gaussian_theta_transformations_2 : algebraic_independence_decomposition_gaussian_theta_transformations_3 := by
  classical
  intro L _ _ n x
  obtain ⟨S, hS, halg⟩ := exists_algebraically_independent_subset_gaussian_theta_transformations x
  set K : IntermediateField ℚ L := IntermediateField.adjoin ℚ (x '' (S : Set (Fin n)))
  have h_algebraic : ∀ j, IsAlgebraic K (x j) := fun j => is_algebraic_adjoin_to_intermediate_field (halg j)
  set E : IntermediateField K L := IntermediateField.adjoin K (Set.range x)
  have : FiniteDimensional K E := by
    have : Finite (Set.range x) := Set.finite_range x |>.to_subtype
    refine IntermediateField.finiteDimensional_adjoin fun y hy => ?_
    obtain ⟨j, rfl⟩ := hy
    exact (h_algebraic j).isIntegral
  let z : Fin n → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  obtain ⟨c, -, -, hc⟩ := single_generator_finite_dim (F := K) (E := E) le_rfl z Finset.univ
  refine ⟨S, fun i => (c i : ℤ), hS.restrictScalars (R := ℤ) (Int.cast_injective), ?_, ?_⟩
  · have hw : ((∑ j, (c j : E) * z j : E) : L) = ∑ i, (((c i : ℤ) : L)) * x i := by
      simp [z]
    rw [← hw]
    exact IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic _)
  · intro i
    have hzi : z i ∈ IntermediateField.adjoin K {∑ j ∈ Finset.univ, (c j : E) * z j} := by
      rw [hc]
      exact IntermediateField.subset_adjoin K _ ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := (IntermediateField.mem_map _ (f := E.val)).mpr ⟨z i, hzi, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    convert map_commutes_homogeneous_component_linear_forms_and_integrality_conditions using 3 <;> simp [z]

end bounded_height_framework_2.gaussian_theta_transformations
