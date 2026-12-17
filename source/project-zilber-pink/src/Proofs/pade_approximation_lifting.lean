import Proofs.etale_lift_frobenius
import Proofs.bounded_field_degree_2
import Proofs.lifting_approximation_properties
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.slice_height_bound
open filtration_structure_module_map_teichmuller_2
theorem opaque_lifting_property_conclusion (el : formal_etale_algebraic_uniqueness) (embed_to_r_vector : power_series_ring_properties) (w : loc_global_hypotheses) : lifting_property_def_pade_approximation_main := fun _ => ⟨1, one_pos, fun p e _ _ r m U V π h d n z hz => by
  obtain ⟨⟨-, _, m'⟩, pa, -, l, -, ac, -⟩ := w.2 p e
  have k : RingHom.ker (IsLocalRing.residue e.W) = project_onto_lie_g p e.W := IsLocalRing.ker_residue.trans
    (m'.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))))
  have hp := e.v.hp.1
  have c : π.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval₂Hom V.j V.t := by
    rw [MvPolynomial.comp_eval₂Hom, h.1, funext h.2]
  have eval_at_point_derivation_wronskian_galois_invariance : induces_etale_map_mod_p p (π.comp (MvPolynomial.eval₂Hom U.j U.t)) := c ▸ V.etale_and_subring
  obtain ⟨f, F, f1, f2, l_fixes_vector_c⟩ := tale_lifting_to_power_series IsLocalRing.residue_surjective k pa.2 (embed_to_r_vector p 1 e.W _ hp pa l).2.2.1.2 U.etale_and_subring eval_at_point_derivation_wronskian_galois_invariance (p_lifts_to_ring el hp U.pad U.etale_and_subring)
    (p_lifts_to_ring el hp V.pad) d (fun t => bot_ne_top (Ideal.jacobson_eq_top_iff.1 (top_le_iff.1
      (t.ge.trans (@IsAdicComplete.le_jacobson_bot _ _ _ V.pad.2))))) (z := z)
    (fun c => (congrArg z (MvPolynomial.eval₂Hom_C ..)).trans (RingHom.congr_fun hz c)) r.local_ring_lift_condition.1.2 r.local_ring_lift_condition.2.2.1 r.ι r.local_ring_lift_condition.2.2.2
  exact ⟨f, F, RingHom.ext fun c => (congrArg f (MvPolynomial.eval₂Hom_C ..)).symm.trans (f1 c), f2, l_fixes_vector_c⟩⟩
end almost_complex_lattice_automorphic.pade_approximation_main.slice_height_bound
