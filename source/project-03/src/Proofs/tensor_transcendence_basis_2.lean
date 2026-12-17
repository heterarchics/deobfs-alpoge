module
public import Proofs.dual_valuation_props
public import Proofs.adjoin_transitivity_valuation
public import Proofs.domain_integrality

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open NumberField Module smooth_frame_approximation_height_bounds
open scoped TensorProduct

namespace tensor_injectivity_transcendence

theorem tensor_product_map_injective_dual_spectrum_kahler {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K L]
    [Algebra K E] [Algebra L E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (algebraMap E E' ∘ x)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E')) := by
  classical
  set factorial_bound_le := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (algebraMap E E' ∘ factorial_bound_le) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (factorial_bound_le ∘ Subtype.val ∘ s.equivFin.symm)
      ((factorial_bound_le.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) factorial_bound_le
  have sieve_exists : ∀ i (n : L), eq.symm (Finsupp.single i n) = factorial_bound_le i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E') (eq.symm f) = Finsupp.linearCombination L (algebraMap E E' ∘ factorial_bound_le) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [sieve_exists, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.linearCombination_single,
        Algebra.smul_def, mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

theorem transcendence_basis_degree_of_omega {K L E E' : Type} [Field K] [Field L] [CharZero L] [Field E] [Field E']
    [Algebra K E] [Algebra L E'] [Algebra E E'] {a : K →+* L}
    (hc : commuting_square_compatible a (algebraMap K E) (algebraMap L E') (algebraMap E E')) {g : ℕ} (x : Fin g → E)
    (hx : IsTranscendenceBasis K x) : finrank E' Ω[E'⁄L] = g := by
  letI : Algebra K L := a.toAlgebra
  letI : Algebra K E' := ((algebraMap L E').comp a).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hc.1 r).symm
  have e₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have hli := hc.2.1
  rw [e₁, e₂] at hli
  have htop : IntermediateField.adjoin L (Set.range (algebraMap E E')) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) ≤
        (IntermediateField.adjoin L (Set.range (algebraMap E E'))).toSubfield :=
      Subfield.closure_le.mpr (Set.union_subset (by rintro _ ⟨l, rfl⟩; exact IntermediateField.algebraMap_mem _ l)
        (IntermediateField.subset_adjoin L _))
    rw [hc.2.2] at hle
    exact eq_top_iff.mpr fun y _ => hle (Subfield.mem_top y)
  have hT := determinant_bound_composition.transcendence_basis_preserved_adjoin_transitivity_valuation x hx (tensor_product_map_injective_dual_spectrum_kahler hli) htop
  obtain ⟨B, -⟩ := determinant_bound_composition.derivations_form_basis_adjoin_transitivity_valuation _ hT.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.mpr hT.isAlgebraic)
  rw [finrank_eq_card_basis B, Fintype.card_fin]

end tensor_injectivity_transcendence

public theorem dual_prop_j_holds : dual_prop_j_dual_space_heights_4 := by
  intro polarization_data_result hLog C hS
  refine ⟨fun n K _ A S pure_shimura_hypothesis m hm => ?_, fun n K _ A S pure_shimura_hypothesis m hm => ?_⟩
  · obtain ⟨L₁, _, _, a, H⟩ := hS n K A S pure_shimura_hypothesis m hm
    refine ⟨L₁, _, ‹_›, a, fun L' _ _ b A' _ hc 𝒩 h_up_result => ?_⟩
    haveI : IsLocalization (⊥ : Submonoid (𝓞 L')) (𝓞 L') := IsLocalization.self bot_le
    have hg := tensor_injectivity_transcendence.transcendence_basis_degree_of_omega hc _ m.isTranscendenceBasis
    rw [polarization_data_result L' (𝓞 L') ⊥ A' 𝒩 h_up_result _ hg]
    exact H L' A'.functionField_abelian_scheme_morphisms b hc
  · exact hLog _ _ _ m _ (fun x hx => integrality_range_property_theorem K A x hx.isIntegral) hm (hS n K A S pure_shimura_hypothesis m hm)

end bounded_height_framework.gaussian_theta_transformations.Dual
