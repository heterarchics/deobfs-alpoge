import Proofs.height_proportionality_relation

namespace matrix_quadratic_forms_2.height_approximation_main

open abelian_variety_computability NumberField Height

private theorem nonneg_s {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m} {X : A.affine_cover_data_matrix_quadratic_forms m} {P q}
    (h : X.asymptotic_quadratic_growth P q) : 0 ≤ q :=
  have key (Q) : 0 ≤ X.conductor_sum Q := Real.sInf_nonneg fun _ ⟨_, _, e⟩ =>
    e ▸ div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  ge_of_tendsto' h fun _ => div_nonneg (add_nonneg (key _) (key _)) (by positivity)

private theorem bound_monotone_in_C {g C C' : ℕ} {x : ℝ} {Ω : symmetric_positive_definite_complex_matrix g} (h : theta_value_is_algebraic_multiple Ω C (C * x)) (hC : C ≤ C') (hx : 0 ≤ x) :
    theta_value_is_algebraic_multiple Ω C' (C' * x) := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hC, c.trans (by gcongr)⟩

theorem monotonicity_of_properties_as_theorem : monotonicity_of_properties := fun c c' le => by
  refine ⟨fun h K _ A m X P q hq => ?_, fun h K _ A m X P q hq g₀ o => ?_, fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_,
    fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_⟩
  all_goals
    have q₀ := nonneg_s hq
    have hC := le A.topological_krull_dim_nat_ramification_uniformization (Module.finrank ℚ K)
  · exact (h K A m X P q hq).imp (.imp fun _ k => ⟨k.1, k.2.1.trans hC, k.2.2⟩) fun k => k.trans (by gcongr)
  · exact (h K A m X P q hq g₀ o).imp fun _ k => ⟨k.1, k.2.trans (by gcongr)⟩
  · obtain ⟨g, hg, Ω, k, k₀, hk, a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨g, hg, Ω, k, k₀, hk.trans hC, a, bound_monotone_in_C b hC q₀⟩
  · have x₀ : 0 ≤ q + Real.log |(discr K : ℝ)| := add_nonneg q₀ (by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _)
    obtain ⟨a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨a.imp fun _ k => ⟨k.1, bound_monotone_in_C k.2 hC x₀⟩, fun Ω k => bound_monotone_in_C (b Ω k) hC x₀⟩

end matrix_quadratic_forms_2.height_approximation_main
