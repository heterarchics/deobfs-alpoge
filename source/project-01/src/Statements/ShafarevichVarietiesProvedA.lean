import Statements.ShafarevichVarieties
import Proofs.computable_height_bounds_2

theorem smooth_curve_field_correspondence.hypersurfaces_identification :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @_root_.derivation_frame_existence.nondegenerate_polynomial ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.derivation_frame_existence.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @_root_.derivation_frame_existence.field_galois_approximation.well_behaved_after_move ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.derivation_frame_existence.computable_ideal_enumeration.computable_cond ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @_root_.derivation_frame_existence.computable_ideal_enumeration.height_bound_theorem ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @_root_.derivation_frame_existence.computable_ideal_enumeration.noetherian_fiberwise_analysis :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_field_correspondence.equiv_centers : ShafarevichVarieties.Hypersurfaces = ((type_of% @computable_height_bounds_2_2.fiber_card) ∧ (type_of% @computable_height_bounds_2_2.explicit_height_bound_theorem)) :=
  rfl

theorem smooth_curve_field_correspondence.varieties_proved : ShafarevichVarieties.Hypersurfaces :=
  smooth_curve_field_correspondence.equiv_centers.mpr ⟨computable_height_bounds_2_2.fiber_card, computable_height_bounds_2_2.explicit_height_bound_theorem⟩
