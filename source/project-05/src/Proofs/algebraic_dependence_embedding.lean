module
public import Proofs.algebraic_specialization
public import Proofs.tensor_domain_over_alg_closed

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial TensorProduct
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

namespace tensor_product_transcendence_degree

theorem algebraic_dependence_implies_homomorphism {E A L n : Type} [Field E] [CommRing A] [CommRing L] [Algebra E A] [Algebra E L]
    (ξ : n → A) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    ∃ φ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range →ₐ[E] L,
      ∀ l, φ ⟨ξ l, X l, aeval_X ξ l⟩ = x l := by
  let f := (aeval ξ : MvPolynomial n E →ₐ[E] A).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have existence_of_differentiable_determinant_function : ∀ q ∈ RingHom.ker f, (aeval x : MvPolynomial n E →ₐ[E] L) q = 0 := fun q hq =>
    h q (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hq))
  refine ⟨(Ideal.Quotient.liftₐ _ (aeval x) existence_of_differentiable_determinant_function).comp (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom,
    fun l => ?_⟩
  have e : (⟨ξ l, X l, aeval_X ξ l⟩ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range) = f (X l) :=
    Subtype.ext (by simp [f])
  have e2 : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (f (X l)) = Ideal.Quotient.mk _ (X l) := by
    rw [AlgEquiv.symm_apply_eq, Ideal.quotientKerAlgEquivOfSurjective_mk]
  rw [AlgHom.comp_apply, e]
  erw [e2]
  rw [Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem embed_two_extensions_into_common_field (k E K K' : Type) [Field k] [Field E] [IsAlgClosed E] [Field K] [Field K']
    [Algebra k E] [Algebra E K] [Algebra E K'] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂), Function.Injective (Algebra.TensorProduct.productMap i i') := by
  haveI := tensor_product_of_domains_is_domain (E := E) (A := K) (B := K')
  letI : Algebra k (FractionRing (K ⊗[E] K')) :=
    ((algebraMap E (FractionRing (K ⊗[E] K'))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K ⊗[E] K'), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K'),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K'), ?_⟩
  have : Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K'))).comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K')) ((IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K')) =
      IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K')) := by
    apply Algebra.TensorProduct.ext' fun a b => ?_
    simp [← map_mul]
  rw [this]
  exact IsFractionRing.injective _ _

end tensor_product_transcendence_degree

namespace gluing_data_structure_derivation_height_main.group_structure_data
variable {E K K' K₂ L : Type} [Field E] [Field K] [Field K'] [Field K₂] [Field L] [Algebra k E] [Algebra k K]
  [Algebra k K'] [Algebra k K₂] [Algebra k L] [Algebra E K] [Algebra E K'] [Algebra E K₂] [Algebra E L]
  [IsScalarTower k E K] [IsScalarTower k E K'] [IsScalarTower k E K₂] [IsScalarTower k E L]

theorem difference_of_maps_in_ideal (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : G.pointed_stalk_hom K} {P' : G.pointed_stalk_hom K'}
    {p p' : G.pointed_stalk_hom L} (hp : P.structure_equivalence_under_substitution E p) (hp' : P'.structure_equivalence_under_substitution E p') :
    (G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) P').structure_equivalence_under_substitution E (p - p') := by
  obtain ⟨b, ξ, x, h_boundedness_2, hpx, -, -, hs⟩ := hp.elim_2 hρ
  obtain ⟨b', index_map_2, x', h_x_prime_2, h_state, -, -, hs'⟩ := hp'.elim_2 hρ
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := E) ξ x hs
  obtain ⟨φ', hφ'⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := E) index_map_2 x' hs'
  let A := (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K).range
  let A' := (aeval index_map_2 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K').range
  let iR : A ⊗[E] A' →ₐ[E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have i_le_k_pow13 : Function.Injective iR := by
    have : iR = (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
      Algebra.TensorProduct.ext' fun a b => by simp [iR]
    rw [this]
    exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
      Subtype.val_injective Subtype.val_injective)
  let lin_map : A ⊗[E] A' →ₐ[E] L := Algebra.TensorProduct.productMap φ φ'
  let z : Fin (r + 1) → A ⊗[E] A' := fun l => (⟨ξ l, X l, aeval_X ξ l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (r + 1) → A ⊗[E] A' := fun l => (1 : A) ⊗ₜ (⟨index_map_2 l, X l, aeval_X index_map_2 l⟩ : A')
  have e1 : (fun l => iR.restrictScalars k (z l)) = fun l => i.restrictScalars k (ξ l) := by
    funext l; simp [iR, z]
  have e2 : (fun l => iR.restrictScalars k (z' l)) = fun l => i'.restrictScalars k (index_map_2 l) := by
    funext l; simp [iR, z']
  have eval_rename_sum_inr_eq_aeval_map : (fun l => lin_map.restrictScalars k (z l)) = x := by funext l; simp [lin_map, z, hφ]
  have bounded_rational_projection_from_linear_map : (fun l => lin_map.restrictScalars k (z' l)) = x' := by funext l; simp [lin_map, z', hφ']
  have hQ := G.base_change_map_ideal_hom_spec hρ (i.restrictScalars k) h_boundedness_2
  have hQ' := G.base_change_map_ideal_hom_spec hρ (i'.restrictScalars k) h_x_prime_2
  rw [← e1] at hQ
  rw [← e2] at hQ'
  rw [← eval_rename_sum_inr_eq_aeval_map] at hpx
  rw [← bounded_rational_projection_from_linear_map] at h_state
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := G.difference_evaluation_exists (iR.restrictScalars k) i_le_k_pow13 (lin_map.restrictScalars k) z z' hQ hQ' hpx h_state
  exact pointed_stalk_hom.eq_of_alg_hom_image iR i_le_k_pow13 lin_map w hw1 exists_lift_with_decomposition

end gluing_data_structure_derivation_height_main.group_structure_data
end valuation_height_bounds_4.derivation_height_main
