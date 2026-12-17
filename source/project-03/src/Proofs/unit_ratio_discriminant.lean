module
public import Proofs.minor_divisibility_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

private theorem unit_ratio_eq_quotient {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    ((((ratio_is_unit B hy o a * (ratio_is_unit B hy o c)⁻¹ : (normalized_weyl_element B y)ˣ) : normalized_weyl_element B y)) : K) =
      y a / y c := by
  simp [ratio_is_unit, div_mul_div_cancel₀ (hy o)]

theorem existence_implies_main_discriminant : existence_implies_main_valuation_ring_division_transfer := by
  intro hc hf hb hd R K _ _ _ g F B T _ _ _ _ _ π cone_satisfaction_2
  obtain ⟨hinj, -, hypothesis_name, h_homogeneous_in_set, -⟩ := cone_satisfaction_2
  have hy := F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system
  have : Nonempty F.base_type := ⟨F.origin⟩
  obtain ⟨eventually_near_zero, hadj, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hc B K F.base_type F.coord hy F.origin
  obtain ⟨e, he, h_deformation⟩ := hb B K F.base_type F.base_type_2 g F.coord π.graded_localization π.base hy
    π.h_minor_is_unit (hf B K F.base_type F.base_type_2 g F.coord π.graded_localization F.origin hy
      (π.faithful F.origin))
  have h_divisibility_6 : ∀ c a b, e.repr (KaehlerDifferential.D B (normalized_weyl_element B F.coord)
      ((ratio_is_unit B hy F.origin a * (ratio_is_unit B hy F.origin c)⁻¹ : (normalized_weyl_element B F.coord)ˣ) :
        normalized_weyl_element B F.coord)) b ∈ ratio_subalgebra_descent_data_frobenius_lifting B (ratio_is_unit B hy F.origin) c := by
    intro c a b
    rw [eventually_near_zero]
    obtain ⟨u, hu⟩ : IsUnit (first_entry_indicator (π.graded_localization.minor π.base) b) := by
      unfold first_entry_indicator
      split_ifs
      exacts [isUnit_one, π.h_minor_is_unit]
    have hmem : (((ratio_is_unit B hy F.origin a * (ratio_is_unit B hy F.origin c)⁻¹ :
        (normalized_weyl_element B F.coord)ˣ) : normalized_weyl_element B F.coord) : K) ∈ adjoin_subalgebra B F.coord c := by
      rw [unit_ratio_eq_quotient]
      exact ratio_in_valuation_ring_graded_localization_algebra F.coord a c
    have boolean_component_weight := π.graded_localization.field_preserves_local_ring hy π.base b hmem
    rw [← he, ← hu] at boolean_component_weight
    have h := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (↑u⁻¹ : B)) boolean_component_weight
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have hsum : ∀ c a, ∃ (m : ℕ) (u v : Fin m → normalized_weyl_element B F.coord),
      (∀ i, u i ∈ ratio_subalgebra_descent_data_frobenius_lifting B (ratio_is_unit B hy F.origin) c ∧
        v i ∈ ratio_subalgebra_descent_data_frobenius_lifting B (ratio_is_unit B hy F.origin) c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B (normalized_weyl_element B F.coord) (v i) := by
    intro c a
    obtain ⟨m, u, v, huv, h⟩ := h_deformation c a
    exact ⟨m, u, v, fun i => ⟨(eventually_near_zero c _).2 (huv i).1, (eventually_near_zero c _).2 (huv i).2⟩, h⟩
  let : Algebra (normalized_weyl_element B F.coord) (T ⊗[B] normalized_weyl_element B F.coord) :=
    Algebra.TensorProduct.rightAlgebra
  obtain ⟨𝒟, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, -, z_sub_x_ne_zero⟩ := hd B (normalized_weyl_element B F.coord) T
    (T ⊗[B] normalized_weyl_element B F.coord) F.base_type g F.order (F.order + 2)
    (mapped_ideal_mv_poly B T F.coord) (ratio_is_unit B hy F.origin) (base_change_pole_unit F B T) F.origin e
    (by omega) (Units.ext (Subtype.ext (div_self (hy _)))) (fun _ => rfl) hadj
    (fun c => aeval_homogeneous_scaling_span_integrality_transcendence c (π.smooth c)) h_divisibility_6 hsum hinj hypothesis_name (h_homogeneous_in_set 2 F.order le_rfl)
  refine ⟨𝒟, h1, fun v => ?_, h3, h4, h5, reduction_coordinate_height_dichotomy, fun i v => ?_⟩
  · rw [h2]
    rfl
  · rw [z_sub_x_ne_zero]
    exact he v i

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
