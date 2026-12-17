import Statements.ShafarevichVarieties
import Proofs.finite_bertini_kolmogorov_2

namespace shafarevich_varieties_characterizations

theorem hypersurfaces_identification :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.derivation_frame_existence.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.derivation_frame_existence.computable_ideal_enumeration.computable_cond ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @_root_.GT.analytic_extension_into_cone ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @_root_.GT.transcendence_basis_derivation_property ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @_root_.ideal_saturation_main_theorems.truncation_cone_approximation ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @_root_.ideal_saturation_main_theorems.base_to_add_hom ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @_root_.ideal_saturation_main_theorems.move ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @_root_.ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @_root_.ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity.equigeneric_ideals ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @_root_.ideal_saturation_main_theorems.effective_ideal_finiteness.smooth_homogeneous ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @_root_.ideal_saturation_main_theorems.effective_ideal_finiteness.generic_position_outside_finite_set ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @_root_.ideal_saturation_main_theorems.valuation_ring_ideal_equivalence.modular_action_structure ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @_root_.ideal_saturation_main_theorems.valuation_ring_ideal_equivalence.equivalent_valuation_sets ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @_root_.ideal_saturation_main_theorems.valuation_ring_ideal_equivalence.transcendence_basis_derivations_condition ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @_root_.ideal_saturation_main_theorems.valuation_ring_ideal_equivalence.isomorphic_divisor_classes :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_case_iff_characterization {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ _root_.ideal_saturation_main_theorems.good_ideal_structure_2.good_ideal_structure n I :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem field_case_is_general_iff_characterization {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ _root_.ideal_saturation_main_theorems.effective_ideal_finiteness.well_behaved_ideal_effective_ideal_finiteness n d I :=
  and_congr (smooth_case_iff_characterization n I) Iff.rfl

theorem canonically_polarised_iff_characterization {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ _root_.ideal_saturation_main_theorems.valuation_ring_ideal_equivalence.ideal_property_n_d n d I :=
  and_congr (smooth_case_iff_characterization n I) Iff.rfl

theorem minimal_surface_iff_characterization {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ _root_.ideal_saturation_main_theorems.valuation_ring_ideal_equivalence.is_quadratic_degree_bound d I :=
  and_congr (field_case_is_general_iff_characterization 2 d I) Iff.rfl

theorem rigid_iff_characterization {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ _root_.ideal_saturation_main_theorems.valuation_ring_ideal_equivalence.is_special_submodule n d I :=
  or_congr (canonically_polarised_iff_characterization n d I) (and_congr Iff.rfl (minimal_surface_iff_characterization d I))

theorem general_case_general_iff_characterization : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ _root_.ideal_saturation_main_theorems.computable_height_bound.effective_bounded_finiteness := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((field_case_is_general_iff_characterization n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((field_case_is_general_iff_characterization n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((rigid_iff_characterization n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((field_case_is_general_iff_characterization n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((field_case_is_general_iff_characterization n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((rigid_iff_characterization n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @finite_bertini_kolmogorov_classification.finite_ideal_classification_with_height_bound) :=
  general_case_general_iff_characterization

theorem varieties_proved : ShafarevichVarieties.Varieties :=
  iff.2 finite_bertini_kolmogorov_classification.finite_ideal_classification_with_height_bound

end shafarevich_varieties_characterizations
