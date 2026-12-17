import Proofs.covering_structure_spectral
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex
open Matrix hiding vec
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace smoothness_elimination_density
variable {n : ℕ} {Y Z Y₀ Z₀ : compact_riemannian_manifold_data n}

theorem mem_source_iff_comap {Φ : Z₀.M ≃ₜ Z.M} {c : refined_local_solution_data n Z.M} {x : Z₀.M} : x ∈ (lift_2 Φ c).source ↔ Φ x ∈ c.source := by
  simp [lift_2]
theorem comap_chain_apply (Φ : Z₀.M ≃ₜ Z.M) (c : refined_local_solution_data n Z.M) (x : Z₀.M) : lift_2 Φ c x = c (Φ x) := rfl
theorem up {π : Y.M → Z.M} {π₀ : Y₀.M → Z₀.M} {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} (h : ∀ y, π (Ψ y) = Φ (π₀ y))
    {c' : refined_local_solution_data n Y.M} {c : refined_local_solution_data n Z.M} (u : le_pow_two π c' c) : le_pow_two π₀ (lift_2 Ψ c') (lift_2 Φ c) := fun y hy => by
  have := u _ (mem_source_iff_comap.1 hy)
  rw [h] at this
  exact ⟨mem_source_iff_comap.2 this.1, this.2⟩
theorem integral_invariant_under_comap (C : dual_map_properties) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (embed_real_vector : covering_structure a Z Γ Y π Ω)
    {c' : refined_local_solution_data n Y.M} {c : refined_local_solution_data n Z.M} (u : le_pow_two π c' c) {z : E n} (hz : z ∈ c'.target) : pull_map Y.g c' z = pull_map Z.g c z := by
  obtain ⟨-, e, t, -⟩ := ((C n a Z Γ Y π Ω embed_real_vector).2.2.2.1 c' c u).2.1 z hz
  unfold pull_map
  rw [embed_real_vector.g, e, t]
theorem energy_functional (C : dual_map_properties) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (embed_real_vector : covering_structure a Z Γ Y π Ω)
    {c' : refined_local_solution_data n Y.M} {c : refined_local_solution_data n Z.M} (u : le_pow_two π c' c) {y : Y.M} (hy : y ∈ c'.source) {θ : E n → Fin n → ℂ}
    (p : local_smooth_frame_condition (pull_map Z.g c) θ (c (π y))) : local_smooth_frame_condition (pull_map Y.g c') θ (c' y) := by
  rw [← (u y hy).2] at p
  unfold local_smooth_frame_condition at p ⊢
  filter_upwards [p, c'.open_target.mem_nhds (c'.map_source hy)] with z primrec_list_int_get hz
  rw [integral_invariant_under_comap C embed_real_vector u hz]
  exact primrec_list_int_get

theorem lift_preserves (C : dual_map_properties) : covering_uniqueness_transfer := by
  intro n a Z Γ Y π Ω embed_real_vector Z₀ Γ₀ Y₀ π₀ Ω₀ Φ Ψ hypothesis_2 h
  obtain ⟨-, -, ex, L, -⟩ := C n a Z Γ Y π Ω embed_real_vector
  obtain ⟨-, -, construction_property, L₀, -⟩ := C n a Z₀ Γ₀ Y₀ π₀ Ω₀ hypothesis_2
  refine ⟨fun b z => (L₀ _ _ (up h (embed_real_vector.fin2_decompose z))).1 (b (π z)), fun ⟨η, hη⟩ => ⟨η ∘ π₀, fun y => ?_⟩, fun μ μ₀ l y => ?_⟩
  · obtain ⟨c₀, c, lattice_height_bound, θ, ψ, h₀, h₁, m₀, m₁, p₀, p₁, ev⟩ := hη (π₀ y)
    rw [← h] at m₁ p₁
    obtain ⟨c_prime, n₀, u₀⟩ := construction_property c₀ y m₀
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) m₁
    refine ⟨c_prime, c', lattice_height_bound, θ, ψ, (L₀ _ _ u₀).1 h₀, (L _ _ u₁).1 h₁, n₀, n₁, energy_functional C hypothesis_2 u₀ n₀ p₀, energy_functional C embed_real_vector u₁ n₁ p₁, ?_⟩
    rw [← (u₀ y n₀).2] at ev
    have nb := c_prime.open_target.mem_nhds (c_prime.map_source n₀)
    have t : Tendsto (fun z => Ψ (c_prime.symm z)) (𝓝 (c_prime y)) (𝓝 (Ψ y)) :=
      (Ψ.continuous.tendsto y).comp (c_prime.tendsto_symm n₀)
    have e : (lift_2 Ψ c' ∘ c_prime.symm) =ᶠ[𝓝 (c_prime y)] (lift_2 Φ c ∘ c₀.symm) := by
      filter_upwards [nb, t.eventually (c'.open_source.mem_nhds n₁)] with z hz hz'
      change c' (Ψ (c_prime.symm z)) = c (Φ (c₀.symm z))
      rw [(u₁ _ hz').2, h, ((L₀ _ _ u₀).2.1 z hz).2.1]
    filter_upwards [ev, nb, e.eventuallyEq_nhds] with z ⟨s, q⟩ hz int_mv_polynomial_eval
    obtain ⟨-, e1, e2, -⟩ := (L₀ _ _ u₀).2.1 z hz
    have phi_preserves_sum_condition : pullback_linear_form (η ∘ π₀) c_prime z = pullback_linear_form η c₀ z := by
      unfold pullback_linear_form
      rw [Function.comp_apply, e1, e2]
    have bounded_rational_projection_from_linear_map : c' (Ψ (c_prime.symm z)) = c (Φ (c₀.symm z)) := int_mv_polynomial_eval.self_of_nhds
    have bounded_height_and_index_main_implication : sqrt_eight_lambda_eta c_prime (lift_2 Ψ c') z = sqrt_eight_lambda_eta c₀ (lift_2 Φ c) z := int_mv_polynomial_eval.fderiv_eq
    rw [phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication]
    exact ⟨s, q⟩
  · obtain ⟨c, W, l₁, l₀⟩ := l (π₀ y)
    rw [← h] at l₁
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) l₁.2.1
    exact ⟨c', W, (L _ _ u₁).2.2 μ W _ n₁ l₁, (L₀ _ _ (up h u₁)).2.2 μ₀ W y (mem_source_iff_comap.2 n₁) l₀⟩
end smoothness_elimination_density

theorem main_result_full_spectral_sl2_analytic : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties → covering_uniqueness_transfer := fun _ C => smoothness_elimination_density.lift_preserves C

end ideal_saturation_main_theorems.spectral_sl2_analytic
