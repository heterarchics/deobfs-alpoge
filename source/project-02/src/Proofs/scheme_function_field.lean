import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace function_field_stalk_valuation

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma generic_point_in_cover_component {U : X.Opens} {z : X} (hz : z ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_open U.isOpen hz

lemma stalk_to_function_field_germ_compat {U : X.Opens} {z : X} (hz : z ∈ U) (h : genericPoint X ∈ U)
    (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.germ_stalkSpecializes_apply hz _ a

lemma stalk_specialization_function_field {y z : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.stalkSpecializes_comp_apply _ _ a

lemma degree_index_injective (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  IsFractionRing.injective _ _

lemma stalk_function_field_unit_iff {z : X} (a : X.presheaf.stalk z) :
    regular_and_invertible z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔ IsUnit a := by
  constructor
  · rintro ⟨kernel_nonzero, -, b, hb⟩
    refine IsUnit.of_mul_eq_one b (degree_index_injective z ?_)
    have h0 : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 := kernel_nonzero
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(map_ne_zero_iff _ (degree_index_injective z)).2 u.ne_zero, ⟨_, rfl⟩, ⟨(u⁻¹ : _), ?_⟩⟩
    exact map_units_inv (algebraMap (X.presheaf.stalk z) X.functionField) u

lemma approximation_constant_zero {z : X} (a : X.presheaf.stalk z) :
    integral_element_at_point z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [← degree_index_injective z hba]
  · exact fun ha => ⟨a, ha, rfl⟩

lemma function_field_nonvanishing_locus_open (f : X.functionField) : IsOpen {z | f ∈ stalk_image_subring z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨a, rfl⟩
  obtain ⟨U, hz, s, rfl⟩ := X.presheaf.exists_germ_eq (x := z) a
  refine ⟨U, fun w hw => ⟨X.presheaf.germ U w hw s, ?_⟩, U.isOpen, hz⟩
  rw [stalk_to_function_field_germ_compat hw (generic_point_in_cover_component hw), stalk_to_function_field_germ_compat hz (generic_point_in_cover_component hz)]

end function_field_stalk_valuation

theorem scheme_function_field_main_result : valuation_ring_implication_j := by
  intro _ X _
  refine ⟨fun f => ⟨function_field_stalk_valuation.function_field_nonvanishing_locus_open f, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_const.and ((function_field_stalk_valuation.function_field_nonvanishing_locus_open f).and (function_field_stalk_valuation.function_field_nonvanishing_locus_open f⁻¹))
  · rintro z ⟨a, rfl⟩
    rw [function_field_stalk_valuation.stalk_function_field_unit_iff, function_field_stalk_valuation.approximation_constant_zero, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  · rintro y z h _ ⟨a, rfl⟩
    exact ⟨_, function_field_stalk_valuation.stalk_specialization_function_field h a⟩
  · intro U h a z hz
    rw [← function_field_stalk_valuation.stalk_to_function_field_germ_compat hz h, function_field_stalk_valuation.stalk_function_field_unit_iff,
      AlgebraicGeometry.Scheme.mem_basicOpen X a z hz]
    exact ⟨⟨_, rfl⟩, Iff.rfl⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
