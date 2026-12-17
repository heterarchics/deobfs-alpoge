module
public import Proofs.derivation_height_nonvanishing
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.bounded_dependence_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem injective_map_preserves_linear_independence {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {e : ℕ} {v : σ → A} (h : bounded_algebraic_dependence e fun i => f (v i)) : bounded_algebraic_dependence e v := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  rw [map_zero, ← hz]
  exact (tensor_product_transcendence_degree.aeval_alg_hom_commute f.toIntAlgHom v H).symm

theorem surj_units_and_elements (S : number_field_setup) {g : ℕ} {θ : S.k} (hA : S.good_element_transcendence_setup g θ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀ ∧ S.lifted_data_construction Z = Set.univ ∧ IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := by
  obtain ⟨-, -, K, _, _, _, _, Z, orthogonal_pair_l, ζ, T₀, morphism_evaluation_at_points, hloc⟩ := hA
  let K₀ := IntermediateField.adjoin S.E (Set.range ζ)
  let h_q : Fin (S.r + 1) → K₀ := fun l => ⟨ζ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_basic_proj : S.ω.base_point_condition orthogonal_pair_l h_q := by
    refine ⟨morphism_evaluation_at_points.1.1, Subtype.ext morphism_evaluation_at_points.1.2.1, fun i => Subtype.val_injective ?_⟩
    have := tensor_product_transcendence_degree.aeval_alg_hom_commute (K₀.val.restrictScalars S.k) h_q (S.ρ i)
    exact this.symm.trans (morphism_evaluation_at_points.1.2.2 i)
  obtain ⟨Z₀, zero_set_exists⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous h_basic_proj.2.2
    ⟨orthogonal_pair_l, h_basic_proj.1, by rw [h_basic_proj.2.1]; exact one_ne_zero⟩
  have is_unit_preserved_under_ring_map : S.G.map S.homogeneous (K₀.val.restrictScalars S.k) Z₀ = Z :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ zero_set_exists) morphism_evaluation_at_points.2.1
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, Z₀, orthogonal_pair_l, h_q, T₀,
    ⟨h_basic_proj, zero_set_exists, AlgebraicIndependent.of_comp K₀.val morphism_evaluation_at_points.2.2.1, fun l => ?_⟩, ?_, ?_⟩
  · refine injective_map_preserves_linear_independence K₀.val.toRingHom K₀.val.toRingHom.injective ?_
    have h := morphism_evaluation_at_points.2.2.2 l
    unfold bounded_dependence_with_constant at h
    convert h using 2 with o
    rcases o with _ | o <;> rfl
  · rw [← S.degree_invariant_under_map K₀.val Z₀, is_unit_preserved_under_ring_map, hloc]
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem automorphism_shift_by_constant (S : number_field_setup) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.pointed_stalk_hom K₀} {orthogonal_pair_l : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    (hζ : S.ω.base_point_condition orthogonal_pair_l ζ) (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ) (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤)
    (h_mem_z_2 : S.lifted_data_construction Z = Set.univ) (Ω : Type) [Field Ω] [Algebra K₀ Ω] [IsAlgClosure K₀ Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω]
    (c : S.G.pointed_stalk_hom S.E) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
      S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω c := by
  have hc : c ∈ S.stabilizer_subgroup_transcendence_setup Z := (S.mem_iff_shift Z c).2 fun p _ => by rw [h_mem_z_2]; exact Set.mem_univ _
  obtain ⟨τ, hτ⟩ := number_field_setup.is_denominator.exists_aut_translating S ⟨orthogonal_pair_l, ζ, hζ, morphism_evaluation_at_points, hgen⟩
  set t : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨c, hc⟩)
  have ht : S.G.map S.homogeneous ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ c := hτ _
  let e : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (t : K₀ ≃+* K₀)
  have he : ∀ x : K₀, e (algebraMap K₀ Ω x) = algebraMap K₀ Ω (t x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x
  let σ : Ω ≃ₐ[S.E] Ω := AlgEquiv.ofRingEquiv (f := e) fun a => by
    rw [IsScalarTower.algebraMap_apply S.E K₀ Ω, he, t.commutes]
  refine ⟨σ, ?_⟩
  have hcomp : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k K₀ Ω) =
      (IsScalarTower.toAlgHom S.k K₀ Ω).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => he x
  have hconst : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) (S.const K₀ c) = S.const Ω c := by
    have e : (IsScalarTower.toAlgHom S.k K₀ Ω).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
        IsScalarTower.toAlgHom S.k S.E Ω :=
      AlgHom.ext fun a => (IsScalarTower.algebraMap_apply S.E K₀ Ω a).symm
    unfold number_field_setup.const
    rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings, e]
  rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings, hcomp, ← S.G.map_map_composition_hahn_series_coefficients_and_embeddings, ht, map_add, hconst]

end valuation_height_bounds_3.derivation_height_main.bounded_dependence_approximation
