import Proofs.abelian_variety_heights
import Proofs.normalized_log_height
set_option autoImplicit false

open Module in
theorem theta_abelian_variety_heights.P.weighted_ad_eigenvalue : theta_abelian_variety_heights.height_logheight_formula := by
  intro ι F _ _ _ i y
  have := Fintype.ofFinite ι
  have f : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgHom.equivFieldRange _).toLinearEquiv.finiteDimensional
  have n : NumberField i.toRatAlgHom.fieldRange := { to_finiteDimensional := f }
  unfold theta_abelian_variety_heights.ht
  refine IsGreatest.csSup_eq ⟨⟨i.toRatAlgHom.fieldRange, n, i.codRestrict i.toRatAlgHom.fieldRange (fun a => ⟨a, rfl⟩) ∘ y, rfl, (height_chain_conjectures.normalized_log_height_ring_hom_invariant _ y).symm⟩, ?_⟩
  rintro _ ⟨K, _, z, e, rfl⟩
  refine le_of_eq ?_
  have : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  have : NumberField (K ⊔ i.toRatAlgHom.fieldRange : theta_abelian_variety_heights.irreducible_bounded_degree) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  exact (height_chain_conjectures.normalized_log_height_ring_hom_invariant (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ i.toRatAlgHom.fieldRange)).toRingHom z).symm.trans
    ((congrArg height_chain_conjectures.log_house (funext fun j => Subtype.ext (congrFun e j).symm)).trans
      (height_chain_conjectures.normalized_log_height_ring_hom_invariant (i.codRestrict (K ⊔ i.toRatAlgHom.fieldRange : theta_abelian_variety_heights.irreducible_bounded_degree) fun a => (le_sup_right : i.toRatAlgHom.fieldRange ≤ K ⊔ i.toRatAlgHom.fieldRange) (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) y))
