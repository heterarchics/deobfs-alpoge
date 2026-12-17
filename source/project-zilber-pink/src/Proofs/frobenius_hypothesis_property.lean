import Proofs.field_axiom_consequences

theorem field_axiom_consequences.opaque_property_from_hypothesis (h : zeta_frobenius_hypotheses_2.combined_hypotheses_zeta_frobenius_hypotheses_2) (S : almost_complex_lattice_automorphic.zeta_measure_structure) : almost_complex_lattice_automorphic.bounded_N_property S := field_axiom_consequences.prop_n_for_all_structures ⟨h.vector_x, h.ch⟩ S
theorem field_axiom_consequences.modular_form_norm_estimates (h : zeta_frobenius_hypotheses_2.combined_hypotheses_zeta_frobenius_hypotheses_2) : ∃ S, almost_complex_lattice_automorphic.bounded_N_property S :=
  Nonempty.elim (field_axiom_consequences.opaque_nonempty_state_machine ⟨h.vector_x, h.ch⟩) fun S => ⟨S, field_axiom_consequences.opaque_property_from_hypothesis h S⟩
