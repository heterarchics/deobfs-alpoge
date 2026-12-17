import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.submodule_witness_continuation
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Metric

theorem extract_witness_from_existential_bounded_field_degree_framework : orbit_boundedness := fun _ a => a.extract_witness_from_existential_bounded_field_degree_framework.imp fun _ h _ ⟨t, ht, x, hx, e⟩ => ⟨t, ht, x, hx, e, h t ht x hx _ e⟩

theorem analytic_continuation_bound_instance : orbit_growth_bound := fun D M κ _ θ 𝒯 _ _ B a x₀ h => by
  obtain ⟨Θ, analytic, -, h_complexity_nn, h0, e⟩ := B.ext a
  obtain ⟨u, v, hu, boolean_component_weight, trace_zero_sl2_subalgebra, e2_matrix_product, s⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin a.m → ℂ) 1)
    (isCompact_singleton (x := D.co D.y₀ x₀)) (isOpen_analyticAt ℂ Θ) fun p m => analytic p ⟨m.1, x₀, h, m.2.symm⟩
  obtain ⟨δ, d0, d⟩ := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).exists_thickening_subset_open hu trace_zero_sl2_subalgebra
  rw [thickening_closedBall d0 zero_le_one] at d
  obtain ⟨δ', h_finrank_nonneg_2, d'⟩ := Metric.isOpen_iff.1 boolean_component_weight _ (e2_matrix_product rfl)
  have c : ∀ᶠ η : ℝ in 𝓝 0, Real.exp (Real.pi * η / M) < δ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using d0)
  obtain ⟨η, ⟨c1, c2, abs_le_one_cases⟩, eta_pos⟩ := (((c.and ((gt_mem_nhds h_finrank_nonneg_2).and (gt_mem_nhds h0))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨η, eta_pos, Θ, fun p m => s ⟨d (ball_subset_ball c1.le m.1), d' (ball_subset_ball c2.le m.2)⟩,
    (e x₀ h).mono fun x k z y hz => k z y fun j => (neg_lt_neg abs_le_one_cases).trans (hz j)⟩

end almost_complex_lattice_automorphic.N.submodule_witness_continuation
