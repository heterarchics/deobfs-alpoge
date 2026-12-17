import Mathlib
import Proofs.idempotent_filtration_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Polynomial NumberField

def splitting_field_of_polynomial (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance splitting_field_is_splitting (P : ℚ[X]) : IsSplittingField ℚ (splitting_field_of_polynomial P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance splitting_field_finite_dimensional_e7_padic_matrix_and_dense_action_3 (P : ℚ[X]) : FiniteDimensional ℚ (splitting_field_of_polynomial P) :=
  IsSplittingField.finiteDimensional _ P

instance splitting_field_is_normal_e7_padic_matrix_and_dense_action_3 (P : ℚ[X]) : Normal ℚ (splitting_field_of_polynomial P) := Normal.of_isSplittingField P

instance splitting_field_is_galois_e7_padic_matrix_and_dense_action_3 (P : ℚ[X]) : IsGalois ℚ (splitting_field_of_polynomial P) :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance splitting_field_is_number_field_e7_padic_matrix_and_dense_action_3 (P : ℚ[X]) : NumberField (splitting_field_of_polynomial P) := {}

theorem every_number_field_embeds_in_splitting_field (L : E.vector_field_and_frame_conditions) [FiniteDimensional ℚ L] :
    ∃ P : ℚ[X], L ≤ splitting_field_of_polynomial P := by
  let b := Module.finBasis ℚ L
  have hint : ∀ i, IsIntegral ℚ ((b i : L) : ℂ) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (IsScalarTower.toAlgHom ℚ L ℂ))
  let P : ℚ[X] := ∏ i, minpoly ℚ ((b i : L) : ℂ)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (hint i)
  refine ⟨P, ?_⟩
  have hb : ∀ i, ((b i : L) : ℂ) ∈ splitting_field_of_polynomial P := by
    intro i
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ _)
  intro a ha
  have h1 := congrArg (fun y : L => (y : ℂ)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
  rw [← h1]
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.smul_mem _ (hb i)

theorem approximation_by_cyclotomic_conditional : main_theorem_conditional_e7_padic_matrix_and_dense_action := by
  intro h_charpoly_eval term_uuwffn L σ r hfd hr
  obtain ⟨c, hc⟩ := h_charpoly_eval
  obtain ⟨P, hle⟩ := every_number_field_embeds_in_splitting_field L
  set L' := splitting_field_of_polynomial P
  let σ' : L' ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)).restrictNormal L'
  have hσ' : ∀ a : L', ((σ' a : L') : ℂ) = σ a := fun a =>
    AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)) L' a
  set rr := r * (discr L').natAbs
  have h_r_le_r_prime : 0 < rr := Nat.mul_pos hr (Int.natAbs_pos.2 (discr_ne_zero L'))
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_coeff_product, -⟩ := hc ℚ L' σ' rr h_r_le_r_prime
  have hdisc : ¬ (p : ℤ) ∣ discr L' := by
    intro h
    apply hpr
    have h2 := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at h2
    exact Dvd.dvd.mul_left h2 r
  obtain ⟨v, boolean_component_weight, zv_pow_eq_one, -⟩ := term_uuwffn ℚ L' (algebraMap L' ℂ) σ' p Q hp hdisc hQ hnorm h_coeff_product
  refine ⟨p, v, boolean_component_weight, fun h => hpr (Dvd.dvd.mul_right h _), fun a ha => ?_⟩
  have h1 := zv_pow_eq_one ⟨a, hle ha⟩
  rw [IntermediateField.algebraMap_apply] at h1
  rw [h1, IntermediateField.algebraMap_apply, hσ']

end almost_complex_lattice_automorphic.E7
