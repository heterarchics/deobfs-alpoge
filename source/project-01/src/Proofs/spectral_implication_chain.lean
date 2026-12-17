import Proofs.local_analytic_factorization
set_option autoImplicit false

noncomputable section
open Filter Topology
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem implication_chain_11 : full_hypothesis_bundle_spectral_sl2_analytic → local_smooth_trivialization → nonvanishing_trace_condition → local_trivialization_with_trace := by
  intro o tm nm σ J J' _ _ D hD p U G G' P hc s hs
  have pj : ∀ t ∈ U, projection_structure_step_filtration_projection σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht =>
    (hD (G' t) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top t ht)).1
  obtain ⟨O, over_spec_of, nhds_eventually, over_spec, Φ, zeta_norm_bounds, mv⟩ := o.homogeneous_valuation_norm_bounds _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s hs
  obtain ⟨μ', h1, h2, h3⟩ := o.local_measure_construction_2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s O Φ nhds_eventually over_spec_of over_spec mv
  refine ⟨O, over_spec_of, over_spec, Φ, μ', ⟨nhds_eventually, fun x t ht => ?_, h2, ?_⟩, h3,
    nm σ J J' D hD p U G G' P hc s O over_spec_of Φ over_spec zeta_norm_bounds fun x => mv x s over_spec_of⟩
  · obtain ⟨A, c₀, c, φ, Q, m, x0, xA⟩ := mv x t ht
    obtain ⟨A', h_a_b_prop, tm_result, sub, hF⟩ := tm σ J J' D hD p U G G' P hc s O Φ A c₀ c φ Q over_spec m _ xA
    have l := h1 A' c₀ c φ Q ⟨h_a_b_prop, sub.trans m.sub, m.h_diff_chart, m.c_prime_is_valid, m.smooth.mono sub, fun q a => m.holo q (sub a),
      fun q a => m.det q (sub a), fun t y a => m.eq t y (sub a)⟩
    refine ⟨A', c₀, c, φ, ⟨l.isOpen, l.sub, l.h_diff_chart, l.c_prime_is_valid, l.smooth, l.holo, l.det, l.eq, l.metric, l.tuple_l_a_P_Q_R, ?_⟩, x0, tm_result⟩
    rintro _ rfl
    exact hF
  · rintro _ rfl t ht
    exact ((hD (G' t) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top t (over_spec ht))).2.2 (G t) (P t) (hc.patch t (over_spec ht))).1.1

end ideal_saturation_main_theorems.spectral_sl2_analytic
