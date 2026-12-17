import Proofs.hypothesis_implication_chain_2

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

open scoped LaurentSeries

private theorem absolute_value_condition_implies_opaque {F E : Type} [Field F] [Field E] [Algebra F E] {g n : ℕ}
    {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : approximation_property_height_bound_conjectures_3 g χ v ι μ) : local_chart_compatibility g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, ho, hl, frame_derivative_formula, -⟩ := h.2.2 k hk
  exact ⟨f, hf ▸ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩), ho, hl, frame_derivative_formula⟩

theorem zero_shift_uniform_height_bound : zero_shift_bound := by
  intro g r ε B h F _ _ hr A S hA h_main_bound_4
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ :=
    h F hr A Fin.elim0 S hA (fun i => i.elim0) fun w hw => by
      obtain ⟨ι, μ, O, B', hd, hO, hB, hs, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := h_main_bound_4 w hw
      exact ⟨ι, μ, O, B', hd, hO, hB, hs, aeval_homogeneous_scaling_span_integrality_transcendence, fun i => i.elim0⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν,
    fun v => (hμ v).imp fun _ => absolute_value_condition_implies_opaque,
    fun v => (hν v).imp fun _ => absolute_value_condition_implies_opaque, hfin, hsum⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
