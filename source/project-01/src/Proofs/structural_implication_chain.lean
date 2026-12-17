import Proofs.homogeneous_ideal_properties
import Proofs.ideal_field_point_existence

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems.W

theorem structural_implication_chain : auxiliary_data_spectral_sl2_analytic → derivation_frame_existence.primcodable_structure.closure_under_arithmetic → entropy_admissibility := by
  intro o _ N n A _ I
  refine ⟨fun d a b h => ⟨⟨h.integral, ?_⟩, trivial_type_class.hom h.cut, fun D hD => ⟨trivial_type_class.up hD h.cut, h.integral, h.canonical⟩⟩,
    fun h => ⟨fun g => ⟨fun k _ φ => trivial_type_class.prime_ideal_preserved_under_group_action o.subst o.move g φ (h.integral k φ), ?_⟩, fun B _ ψ => ⟨fun k _ φ => ?_, ?_⟩,
      fun _ => ?_⟩⟩
  · obtain ⟨e, γ, h1⟩ := h.canonical
    exact trivial_type_class.existence_of_witness_ideal_theory_field_points h1
  · obtain ⟨e, γ, h1, -⟩ := (o.gl_action_preserves_val N n 0 0 A I g).1 0 _ (trivial_type_class.trivial_ideal_case h.smooth)
    exact trivial_type_class.existence_of_witness_ideal_theory_field_points h1
  · rw [trivial_type_class.mul_mem_pow_subgroup]
    exact h.integral k _
  · exact trivial_type_class.existence_of_witness_ideal_theory_field_points (index_type_main.predicate_preserved_under_ring_map_radical_and_directional_derivative_transfer ψ I _ (trivial_type_class.trivial_ideal_case h.smooth))
  · obtain ⟨L, _, ψ, x, hx⟩ := trivial_type_class.evaluation_2 (I := I) fun k _ φ => (h.integral k φ).imp fun P hP => ⟨hP.1, hP.2.1⟩
    obtain ⟨w, hw, -⟩ := h.smooth L ψ x hx.1 hx.2
    exact trivial_type_class.le hw

end ideal_saturation_main_theorems.W
