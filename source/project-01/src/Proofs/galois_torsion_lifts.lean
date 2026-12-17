import Proofs.galois_ring_integers
import Proofs.exponential_object_data

namespace axiom_bundle

open CategoryTheory AlgebraicGeometry NumberField galois_stabilizer_arithmetic
variable {K F M : field_structure_def}

theorem map_compose_ring_hom {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : proper_integral_group_object_galois_stabilizer_arithmetic K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : valuation_ring_structure A i) :
    (valuation_ring_structure.map A ψ h P).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification ψ ≫ P.additive_spec_hom_left_component := rfl

theorem map_injective_for_fields {K R R' : Type} [Field K] [Field R] [Field R'] (A : proper_integral_group_object_galois_stabilizer_arithmetic K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (valuation_ring_structure.map A ψ h) := by
  intro P Q e
  have : Flat (spec_map_of_ring_hom_abelian_variety_classification ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (spec_map_of_ring_hom_abelian_variety_classification ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (spec_map_of_ring_hom_abelian_variety_classification ψ)
  exact valuation_ring_structure.ext ((cancel_epi (spec_map_of_ring_hom_abelian_variety_classification ψ)).mp (congrArg valuation_ring_structure.additive_spec_hom_left_component e))

theorem torsion_element_lifts_kz_exponential_property (h : n_torsion_cardinality_formula) {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
    (he : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ) {n : ℕ} (hn : n ≠ 0) {P : valuation_ring_structure A σ} (hP : n • P = 0) :
    ∃ Q : main_structure_unitary_approximation_setup A, valuation_ring_structure.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup A) n).ker → (nsmulAddMonoidHom (α := valuation_ring_structure A σ) n).ker :=
    fun Q => ⟨valuation_ring_structure.map A e he Q.1, by
      show n • valuation_ring_structure.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A algebraic_closure_Q_galois_stabilizer_arithmetic (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) n hn
  have : Finite (nsmulAddMonoidHom (α := valuation_ring_structure A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (map_injective_for_fields A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem pi_T_nonzero_implies_sigma : Nonempty (algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)⟩

theorem fixed_point_in_subfield [NumberField K] {z : algebraic_closure_Q_galois_stabilizer_arithmetic} (h : ∀ g : stabilizer_of_intermediate_field K, g.1 z = z) : z ∈ K := by
  have := main_rank_bound.is_galois_extension_galois_ring_of_integers K
  have h1 : z ∈ (⊥ : IntermediateField K algebraic_closure_Q_galois_stabilizer_arithmetic) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {C : proper_integral_group_object_galois_stabilizer_arithmetic M} {a : refined_local_solution_data A} {b : refined_local_solution_data B} {c : refined_local_solution_data C}
end axiom_bundle
