import Proofs.root_ball_complement_topology
import Proofs.meromorphic_pole_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.meromorphic_pole_approximation
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem differentiable_on_composition_meromorphic_pole_approximation (sh : covering_basic_properties) (hC : C.valid_branch_chart) (h : C.chart_parametrization_condition β e σ r) {f : X → ℂ}
    (hf : C.holomorphic_on_chart f) (i : Fin k) : DifferentiableOn ℂ (f ∘ σ i) (punctured_disk (e i) r) := by
  intro s₀ hs₀
  obtain ⟨-, -, hσ, hmem⟩ := h.2.2.1 i
  have hD := (punctured_disk_root_topology.punctured_disk_is_open (e i) r).mem_nhds hs₀
  obtain ⟨ρ, hρ, τ, hτ, h_sum_elim⟩ := local_section_through_point sh hC (hmem s₀ hs₀).1
  have aeval_height_bound_height_valuation_bounds := (sh 1 X C hC).2.2.2.1 _ τ hτ _ (mem_ball_self hρ)
  rw [h_sum_elim] at aeval_height_bound_height_valuation_bounds
  have ht : Tendsto (σ i) (𝓝 s₀) (𝓝[C.Ω] (σ i s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt hD, mem_of_superset hD fun s hs => (hmem s hs).1⟩
  have heq : f ∘ σ i =ᶠ[𝓝 s₀] (f ∘ τ) ∘ fun s (_ : Fin 1) => branch_map (β i) (e i) s := by
    filter_upwards [ht.eventually aeval_height_bound_height_valuation_bounds, hD] with s hs h_pow
    simp only [Function.comp_apply]
    rw [← punctured_disk_root_topology.parametrization_evaluation_identity h i h_pow, hs]
  have h_mid_2 : DifferentiableAt ℂ (f ∘ τ) fun _ => branch_map (β i) (e i) s₀ := by
    rw [← punctured_disk_root_topology.parametrization_evaluation_identity h i hs₀]
    exact (hf _ τ hτ).differentiableAt (ball_mem_nhds _ hρ)
  have hp : DifferentiableAt ℂ (fun s (_ : Fin 1) => branch_map (β i) (e i) s) s₀ :=
    differentiableAt_pi.2 fun _ => punctured_disk_root_topology.opaque_function_differentiable_at_nonzero _ _ hs₀.1
  exact ((h_mid_2.comp s₀ hp).congr_of_eventuallyEq heq).differentiableWithinAt

theorem norm_power_times_one_plus_norm_sq_bounded (b : Option ℂ) (e : ℕ) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ (2 * e) * (1 + ‖branch_map b e s‖ ^ 2) ≤ c := by
  have h₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun s hs => by simpa using hs)
  cases b with
  | none =>
    refine ⟨2, ?_⟩
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs₀
    have hp : ‖s‖ ^ (2 * e) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have : ‖s‖ ^ (2 * e) * ‖branch_map none e s‖ ^ 2 = 1 := by
      simp only [branch_map, Option.elim, norm_inv, norm_pow]
      rw [mul_comm 2 e, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_pow]
    linarith
  | some b =>
    refine ⟨1 * (1 + (‖b‖ + 1) ^ 2), ?_⟩
    filter_upwards [h₁] with s hs
    have : ‖branch_map (some b) e s‖ ≤ ‖b‖ + 1 := by
      refine (norm_add_le b (s ^ e)).trans ?_
      rw [norm_pow]
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hs
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hs

theorem meromorphic_at_composition (sh : covering_basic_properties) (hC : C.valid_branch_chart) (h : C.chart_parametrization_condition β e σ r) {f : X → ℂ}
    (hf : C.polynomial_growth_holomorphic f) (i : Fin k) : MeromorphicAt (f ∘ σ i) 0 := by
  obtain ⟨he, -, -, hmem⟩ := h.2.2.1 i
  have hD := punctured_disk_root_topology.punctured_ball_in_punctured_nhds he h.1
  obtain ⟨a, K, hK, hb⟩ := (analytic_on_growth_bound_eventually hf).exists
  obtain ⟨c, hc⟩ := norm_power_times_one_plus_norm_sq_bounded (β i) (e i)
  set D : ℂ → ℂ := fun s => MvPolynomial.eval (fun _ => branch_map (β i) (e i) s) C.Δ with hd_def
  have h_sum_le_height : MeromorphicAt D 0 := punctured_disk_root_topology.eval_composed_with_opaque_meromorphic_at_zero _ _ _
  have hg : MeromorphicAt (fun s => D s ^ a * f (σ i s)) 0 := by
    refine meromorphic_at_from_pole_bound (N := 2 * e i * (a * (C.Δ.totalDegree + 1)))
      (c := K * c ^ (a * (C.Δ.totalDegree + 1))) ?_ ?_
    · filter_upwards [hD] with s hs
      refine DifferentiableAt.mul (DifferentiableAt.pow ?_ a)
        ((differentiable_on_composition_meromorphic_pole_approximation sh hC h hf.1 i).differentiableAt ((punctured_disk_root_topology.punctured_disk_is_open _ _).mem_nhds hs))
      exact ((multivariate_polynomial_differentiable C.Δ) _).comp s
        (differentiableAt_pi.2 fun _ => punctured_disk_root_topology.opaque_function_differentiable_at_nonzero _ _ hs.1)
    · filter_upwards [hD, hc] with s hs hcs
      have hx := hb _ (hmem s hs).1
      rw [punctured_disk_root_topology.norm_sq_eq_2, punctured_disk_root_topology.parametrization_evaluation_identity h i hs] at hx
      calc _ ≤ ‖s‖ ^ (2 * e i * (a * (C.Δ.totalDegree + 1))) *
            (K * (1 + ‖branch_map (β i) (e i) s‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by
            rw [norm_mul, norm_pow]; gcongr
        _ = K * (‖s‖ ^ (2 * e i) * (1 + ‖branch_map (β i) (e i) s‖ ^ 2)) ^ (a * (C.Δ.totalDegree + 1)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr
  refine (hg.div (h_sum_le_height.pow a)).congr ?_
  filter_upwards [hD] with s hs
  have kernel_nonzero : D s ≠ 0 := by
    have := hC.2.1 _ (hmem s hs).1
    rwa [punctured_disk_root_topology.parametrization_evaluation_identity h i hs] at this
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ kernel_nonzero)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.meromorphic_pole_approximation
