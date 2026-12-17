import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.galois_cover_action

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec CategoryTheory AlgebraicGeometry

theorem witness_map_surjectivity : surjectivity_of_witness_map := by
  intro K _ A e m c U t u hu k Z
  obtain ⟨X, sym_implies, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hact⟩ := surjectivity_of_witness_map.finite_ball_covering hu Z
  obtain ⟨Y, hY⟩ := X.quotient_exists_theta_galois_modular_2
  refine ⟨Y, hY.period.trans sym_implies, fun a => ?_, fun σ a a' => ?_⟩
  · rw [shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ▸ (hY.mem_iff b).1 hb
    · intro h
      obtain ⟨l, rfl⟩ := Z.kernel a h
      refine ⟨(fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)), (hY.mem_iff _).2 ?_, ?_⟩
      · rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
        convert h using 2
        ext <;> simp [lattice_span, replace_form]
      · ext <;> simp [lattice_span, replace_form]
  · rw [hY.action_equiv_iff, abelian_cover_data.row_op_closed_property, ← hact, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    exact ⟨fun h => (congrArg valuation_ring_structure.additive_spec_hom_left_component h).symm, fun h => valuation_ring_structure.ext h.symm⟩

end matrix_quadratic_forms_2.height_approximation_main
