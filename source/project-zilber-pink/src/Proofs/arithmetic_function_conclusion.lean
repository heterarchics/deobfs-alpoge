import Proofs.bounded_field_degree
import Proofs.bounded_field_degree_framework
import Proofs.coefficient_transfer_property
import Proofs.ackermann_vanishing_realization

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic
theorem assemble_main_structure (x : flow_uniqueness_and_extension) (w : zeta_frobenius_hypotheses_2.combined_hypotheses_zeta_frobenius_hypotheses_2) (a : X.auxiliary_condition_e) {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (k : J.eight_dim_index F) (n : uniform_filtration_lift_structure F S) (e : uniform_liftability F S)
    (c : X.transfer_property_coefficient_bounds F) (s : X.main_claim_60_from F S) (d : X.prop_step_bound_10_to_30 F) (h : X.property_b_construction F S) (m : X.m_def_14 F S) : X.secondary_theorem_hypotheses (iterate_99 F) S := fun D R r₀ _ u v r2 l => by
  have l1 := J.infl_le_one_step g R
  have u1 := integral_dependence_proof.diag_bound_mono u l1
  have choice_q_H_pi_bound : ack 8 (F (F R)) ≤ iterate_99 F R := (k _).trans (integral_dependence_proof.iterate_bound_by_threshold g (k := 3) (by decide))
  obtain ⟨⟨c₁, c₂, a1, ζ, a2, a3⟩, b⟩ := x w S D (F (F R)) r₀ v ⟨a _ (u1.1.trans (J.infl_le_one_step g _)), e D _ u1 v,
    (n.nm D 3 _ u1 ⟨by decide, dvd_rfl, le_trans (by decide) u1.1⟩).ζ, fun t => ⟨s D _ (c D R u v t), d D _ (c D R u v t), h D _ (c D R u v t),
      fun j => m D _ j u1⟩⟩ r2 (l.trans (l1.trans (J.infl_le_one_step g _)))
  exact ⟨⟨c₁, c₂, a1.trans choice_q_H_pi_bound, ζ, gl_scaling_invariance.monotone_nat_index a2 choice_q_H_pi_bound, a3⟩, fun t => (b t).imp fun _ y => y.imp fun _ y => ⟨y.1.trans choice_q_H_pi_bound, y.2⟩⟩
end fast_growing_bounds_algebraic.bounded_field_degree_framework
