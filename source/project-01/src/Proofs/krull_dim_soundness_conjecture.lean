import Proofs.integral_closure_equiv
import Proofs.standard_etale_chart

namespace abelian_variety_classification

open CategoryTheory AlgebraicGeometry MonObj NumberField Module galois_stabilizer_spec matrix_quadratic_forms_2 solution_search_encoding

def soundness_predicate (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (witness_data_type_abelian_variety_classification (Fin n → ℚ)))) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, basis_multiplication_table β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    ∀ x ∈ out, ∃ A : proper_integral_group_scheme K, A.cover_structure b δ ∧ cone_lift_structure (β.equivFun.symm ·) x A

def main_conjecture_abelian_variety_classification : Prop :=
  (∀ (F : Type) [Field F] (A : proper_integral_group_scheme F), ∃ n : ℕ, topologicalKrullDim A.X.left = n) ∧
    (∀ (K : intermediate_field_Q_abelian_variety_classification) (A : proper_integral_group_scheme K), topologicalKrullDim A.X.left = A.topological_krull_dim_nat_ramification_uniformization ∧ ∀ (B : proper_integral_group_scheme K) m o
      (Z : Set (Fin m → _)), (A.toGrp ≅ B.toGrp) → B.cone_structure_probabilistic_independence_bounds o Z → A.cone_structure_probabilistic_independence_bounds o Z) ∧
    ∀ e C, soundness_predicate fun T => full_partial_solution_search_definition T e C

open axiom_bundle.standard_etale_charts galois_stabilizer_arithmetic.approximation_spec_factorization galois_stabilizer_arithmetic.etale_algebra_analytic_topology in
theorem topological_krull_dim_is_finite {F : Type} [Field F] (A : proper_integral_group_scheme F) : ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := exists_standard_etale_chart ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((krull_dim_lower_bound_from_retraction C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (torus_section C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', morphism_evaluation_at_points⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val morphism_evaluation_at_points, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.subalgebra_inclusion θ y))

theorem topological_krull_dim_equals {K : intermediate_field_Q_abelian_variety_classification} (A : proper_integral_group_scheme K) : topologicalKrullDim A.X.left = A.topological_krull_dim_nat_ramification_uniformization := by
  obtain ⟨n, h⟩ := topological_krull_dim_is_finite A
  rw [proper_integral_group_scheme.topological_krull_dim_nat_ramification_uniformization, h]
  rfl

theorem sound (e C) : soundness_predicate fun T => full_partial_solution_search_definition T e C := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : algebraic_closure_Q_abelian_variety_classification)) = encode_2 β := funext fun v => by
    rw [encode_2, Basis.equivFun_symm_apply]
  have e₂ : encode_2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, -⟩ := main_existence_with_height_bound table
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom) (composed_bound_function_matrix_quadratic_forms e C (b + n)) b
  rw [e₂] at sound
  rw [e₁]
  exact ⟨out, mem, fun x hx => (sound x hx).elim fun A k => ⟨integral_closure_to_algebra A, ring_membership_equiv.2 k.1, .surj_membership_lift k.2⟩⟩

open private affine_cover_data_matrix_quadratic_forms.reindex_T affine_cover_data_matrix_quadratic_forms.pullback_chart_iff from Proofs.birational_pullback_chart in
theorem invariant_under_iso_abelian_variety_classification_2 {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} (i : A.toGrp ≅ B.toGrp) {m} {o : Fin m → _} {Z}
    (h : B.cone_structure_probabilistic_independence_bounds o Z) : A.cone_structure_probabilistic_independence_bounds o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := valuation_ring_char_property.1 h
  refine valuation_ring_char_property.2 ⟨affine_cover_data_matrix_quadratic_forms.reindex_T c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c]
    have : (0 : main_structure_unitary_approximation_setup A.forget_to_base_structure).additive_spec_hom_left_component ≫ f.hom.left = (0 : main_structure_unitary_approximation_setup B.forget_to_base_structure).additive_spec_hom_left_component :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.hom ≫ f.hom), (affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c f _ y).2 ?_⟩
    have : P.additive_spec_hom_left_component = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

theorem main_conjecture_holds_abelian_variety_classification : main_conjecture_abelian_variety_classification :=
  ⟨fun _ _ => topological_krull_dim_is_finite, fun _ A => ⟨topological_krull_dim_equals A, fun _ _ _ _ i => invariant_under_iso_abelian_variety_classification_2 i⟩, sound⟩

end abelian_variety_classification
