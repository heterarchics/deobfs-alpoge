import Proofs.spec_preimage_global_sections
import Proofs.homogenize_closed_set

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_3.derivation_height_main

noncomputable section

namespace scheme_lifts_and_open_cover

theorem scheme_point_in_open_iff_top_le_preimage {X : Scheme} (x : X) (U : X.Opens) : x ∈ U ↔ ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := by
  constructor
  · intro h s _
    change (X.fromSpecResidueField x) s ∈ U
    rwa [Scheme.fromSpecResidueField_apply]
  · intro h
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have hs := h (show s ∈ (⊤ : (Spec (X.residueField x)).Opens) from trivial)
    change (X.fromSpecResidueField x) s ∈ U at hs
    rwa [Scheme.fromSpecResidueField_apply] at hs

variable {K : setup_hypotheses_bundle} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : torque_structure K}
  {T : functor_structure ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X)}
  (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ)

omit hψ in
theorem exists_spec_morphism_with_open_condition (x : G.X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (f : Spec (.of L) ⟶ G.X.left), f ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability (algebraMap K L) ∧
      ∀ U : G.X.left.Opens, x ∈ U ↔ ⊤ ≤ f ⁻¹ᵁ U :=
  ⟨G.X.left.residueField x, inferInstance,
    RingHom.toAlgebra (Spec.preimage (G.X.left.fromSpecResidueField x ≫ G.X.hom)).hom,
    G.X.left.fromSpecResidueField x, (Spec.map_preimage _).symm, scheme_point_in_open_iff_top_le_preimage x⟩

theorem cover_is_top : ⨆ j : {j // T.good_parametrization_structure j}, nonvanishing_locus_open_subscheme hψ j.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨L, _, _, f, hK, hmem⟩ := exists_spec_morphism_with_open_condition (G := G) x
  have hP := recover_point_roundtrip (ψ := ψ) f hK
  obtain ⟨j, y, hy⟩ := T.cover (mk_point_from_iso (ψ := ψ) f hK)
  have h := (preimage_covering_iff_existence hψ _ j).2 ⟨y, hy⟩
  rw [hP] at h
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, T.affine_open_contains_evaluation_range hy⟩, (hmem _).2 h⟩

variable {j : Fin (r + 1)} (hj : T.good_parametrization_structure j)

theorem inf_of_basic_opens {i : Fin (r + 1)} (hi : T.good_parametrization_structure i) :
    nonvanishing_locus_open_subscheme hψ j ⊓ nonvanishing_locus_open_subscheme hψ i = G.X.left.basicOpen (ratio_def hψ hj i) := by
  ext x
  obtain ⟨L, _, _, f, hK, hmem⟩ := exists_spec_morphism_with_open_condition (G := G) x
  have hP := recover_point_roundtrip (ψ := ψ) f hK
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf, hmem, hmem, hmem, ← hP]
  constructor
  · rintro ⟨hxj, hxi⟩
    exact (basic_open_unit_criterion hxj _).2 ((unit_criterion_via_stalk_map hψ hj hi _ hxj).1 hxi)
  · intro hx
    have hxj : ⊤ ≤ _ ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ j := 
      hx.trans (Scheme.Hom.preimage_mono _ (G.X.left.basicOpen_le (ratio_def hψ hj i)))
    exact ⟨hxj, (unit_criterion_via_stalk_map hψ hj hi _ hxj).2 ((basic_open_unit_criterion hxj _).1 hx)⟩

theorem ratio_multiplicativity {i : Fin (r + 1)} (hi : T.good_parametrization_structure i) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ G.X.left) (h_i : ⊤ ≤ P ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ i) (h_nonvanish_3 : ⊤ ≤ P ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ j)
    (l : Fin (r + 1)) : gen_element_of_index_schanuel_main_existence P _ (ratio_def hψ hj l) = gen_element_of_index_schanuel_main_existence P _ (ratio_def hψ hj i) * gen_element_of_index_schanuel_main_existence P _ (ratio_def hψ hi l) := by
  letI : Algebra K R := (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra
  have hK : P ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R) := (Spec.map_preimage _).symm
  have hP := recover_point_roundtrip (ψ := ψ) P hK
  have h_eval_via_sections := evaluation_via_chosen_sections hψ hj (mk_point_from_iso (ψ := ψ) P hK) (by rw [hP]; exact h_nonvanish_3)
  have h_eval_sections := evaluation_via_chosen_sections hψ hi (mk_point_from_iso (ψ := ψ) P hK) (by rw [hP]; exact h_i)
  rw [hP] at h_eval_via_sections h_eval_sections
  exact congrFun (T.shift_le_eq_smul h_eval_via_sections h_eval_sections) l

omit hj in
def torsor_construction : G.chart_data_matrix_quadratic_forms (r + 1) where
  good_parametrization_structure := T.good_parametrization_structure
  domain j := nonvanishing_locus_open_subscheme hψ j.1
  ratio j := ratio_def hψ j.2
  affine j := is_affine_open_subscheme j.2 hψ
  cover := cover_is_top hψ
  chosen_section_at_j_is_one j := chosen_section_at_j_is_one hψ j.2
  inf_eq i j := inf_of_basic_opens hψ j.2 i.2
  ratio_mul _ _ P i j l hi hj := ratio_multiplicativity hψ j.2 i.2 P hi hj l
  generate j s := by
    obtain ⟨p, hp⟩ := lift_through hψ j.2 s
    exact ⟨p, fun R _ e P h => hp R e P.left (Over.w P) h⟩

omit hj in
theorem torsor_equiv_characterization (P : T.tree_truncation_data hypothesis_bundle_discriminant_height_main) (y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main) :
    T.compatibility_condition_extension_data_boundedness P y ↔ (torsor_construction hψ).unit_ratio_condition (ψ hypothesis_bundle_discriminant_height_main P).toMul y := by
  constructor
  · rintro ⟨j, hy, hat⟩
    have hj := T.affine_open_contains_evaluation_range hat
    have h := (preimage_covering_iff_existence hψ P j).2 ⟨_, hat⟩
    refine ⟨⟨j, hj⟩, h, hy, fun i => ?_⟩
    have e := congrFun (T.shift_le_eq_smul hat (evaluation_via_chosen_sections hψ hj P h)) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [inv_mul_cancel₀ hy, _root_.one_mul] at e
    change y i = y j * gen_element_of_index_schanuel_main_existence _ _ (ratio_def hψ hj i)
    rw [← e, ← _root_.mul_assoc, mul_inv_cancel₀ hy, _root_.one_mul]
  · rintro ⟨⟨j, hj⟩, h, hy, frame_derivative_formula⟩
    refine ⟨j, hy, ?_⟩
    convert evaluation_via_chosen_sections hψ hj P h using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [frame_derivative_formula i, ← _root_.mul_assoc, inv_mul_cancel₀ hy, _root_.one_mul]
    rfl

end scheme_lifts_and_open_cover

open scheme_lifts_and_open_cover in
theorem main_result_diophantine_geometry_main : scheme_lifts_and_open_cover := by
  intro K G r κ ρ T ψ hψ
  exact ⟨⟨torsor_construction hψ, fun _ => Iff.rfl, torsor_equiv_characterization hψ⟩, closed_set_polynomial_characterization_scheme_lifts_and_open_cover hψ⟩

end

end abelian_variety_computability.torque_structure
