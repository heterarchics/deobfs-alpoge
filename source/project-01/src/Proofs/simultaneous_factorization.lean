import Proofs.transcendence_witness
import Proofs.approx_ring_homomorphism

set_option autoImplicit false
namespace transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure
open Filter derivation_frame_existence.primcodable_structure

theorem resolution_transfer_to_subfield : transcendence_main_conjectures.subgroup_bound_via_pairing := by
  intro E K _ _ Ω _ _ h r_log_bound b m p c τ u f ⟨p0, p1, p2, main_composite_result_height_bounds, fr, pair_zero_eq_eq, t0, v, r, embed_real_vector⟩
  classical
  obtain ⟨ψ, a⟩ := exists_approx_ring_hom h
  obtain ⟨S, ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure, pointwise_has_witness⟩, z, o, h_mono_bound, bounded_solvability⟩ := (((a.image_of_e_as_finset fr).and ((a.map_ne_zero_2 pair_zero_eq_eq).and ((eventually_all.2 fun i => a.map_ne_zero_2 (t0 i)).and
    ((eventually_all.2 fun j => (a.map_ne_zero_2 (r j).1).and (a.to_matrix (u j) (v j))).and ((eventually_all.2 fun j => eventually_all.2 fun i => a.exists_root_extending_independent_tuple ((r j).2 i)).and
      (a.val_compatibility embed_real_vector)))))).and (a.zero_2.and (a.one_2.and ((eventually_all.2 fun j => (a.map_div_2 (to_matrix (u j) (v j) ^ m) f).and (a.pow (to_matrix (u j) (v j)) m)).and
        (eventually_all.2 fun j => eventually_all.2 fun k => a.sigma_tendsto_at_top (to_matrix (u j) (v j) ^ m / f) τ (u j) 1 k))))).exists
  refine r_log_bound b m p c (fun i => ψ S (τ i)) (fun j i => ψ S (u j i)) (ψ S f) ⟨p0, p1, p2, main_composite_result_height_bounds, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, fun j i i' => ψ S (v j i i'),
    fun j => ⟨(existence_of_z_v_t_pi j).2 ▸ (existence_of_z_v_t_pi j).1, field_extension_rational_function_closure j⟩, ?_⟩
  simp only [bounded_solvability, z, o, fun j => (h_mono_bound j).1, fun j => (h_mono_bound j).2, fun j => (existence_of_z_v_t_pi j).2] at pointwise_has_witness
  exact pointwise_has_witness

end transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure
