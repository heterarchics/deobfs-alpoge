import Proofs.normalized_eval_bounded
import Proofs.compact_discriminant_bounds
import Proofs.meromorphic_pole_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.meromorphic_pole_approximation
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

theorem mv_poly_local_bound (Δ : MvPolynomial (Fin 1) ℂ) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {e : ℕ} (he : 0 < e) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => branch_map b e s) Δ‖ ≤
      c * ‖s‖ * (1 + ‖branch_map b e s‖ ^ 2) ^ (Δ.totalDegree + 1) := by
  cases b with
  | none =>
    obtain ⟨C, hC, h⟩ := polynomial_eval_growth_bound_discriminant_height_main Δ
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)]
      with s hs hs₁
    have hs₀ : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h₁ : 1 ≤ ‖s‖ * ‖branch_map none e s‖ := by
      change 1 ≤ ‖s‖ * ‖(s ^ e)⁻¹‖
      rw [norm_inv, norm_pow, ← div_eq_mul_inv, one_le_div (pow_pos hs₀ e)]
      exact pow_le_of_le_one hs₀.le (mem_closedBall_zero_iff.1 hs₁) he.ne'
    have h₂ : 1 ≤ ‖s‖ * (1 + ‖branch_map none e s‖ ^ 2) :=
      h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖branch_map none e s‖ - 1)]) hs₀.le)
    have h₃ := h fun _ => branch_map none e s
    rw [punctured_disk_root_topology.norm_sq_eq_2] at h₃
    refine h₃.trans ?_
    calc _ = C * (1 + ‖branch_map none e s‖ ^ 2) ^ Δ.totalDegree * 1 := (mul_one _).symm
      _ ≤ C * (1 + ‖branch_map none e s‖ ^ 2) ^ Δ.totalDegree * (‖s‖ * (1 + ‖branch_map none e s‖ ^ 2)) := by gcongr
      _ = _ := by ring
  | some c =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval (fun _ => c + s ^ e) Δ) 0 :=
      (multivariate_polynomial_differentiable Δ _).comp 0 (f := fun (s : ℂ) (_ : Fin 1) => c + s ^ e) (by fun_prop)
    obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
    refine ⟨C, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.bound] with s hs
    simp only [zero_pow he.ne', add_zero, hb c rfl, sub_zero] at hs
    refine hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    exact le_add_of_nonneg_right (by positivity)

theorem meromorphic_function_chart (sh : covering_basic_properties) {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1}
    (hC : C.valid_branch_chart) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h : C.chart_parametrization_condition β e σ r) {f : X → ℂ} (hf : C.holomorphic_on_chart f) (hm : ∀ i, MeromorphicAt (f ∘ σ i) 0) : C.polynomial_growth_holomorphic f := by
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => pole_bound_from_meromorphic (hm i)).exists
  have hp : ContinuousOn C.p C.Ω := (sh 1 X C hC).1
  have hρ : Continuous (ratio_def C.Δ) :=
    (multivariate_polynomial_differentiable C.Δ).continuous.norm.div ((continuous_const.add squared_norm_continuous_on_complex_vectors).pow _)
      fun ξ => (pow_pos (one_plus_sum_sq_norms_pos ξ) _).ne'
  have hG : ContinuousOn (fun x => ratio_def C.Δ (C.p x) ^ N * ‖f x‖) C.Ω :=
    ((hρ.comp_continuousOn hp).pow N).mul ((sh 1 X C hC).2.2.2.2.2.1 f hf).norm
  obtain ⟨c, hc⟩ := punctured_disk_root_topology.global_bound_from_local_bounds sh hC h hG fun i => by
    obtain ⟨he, hβ, -⟩ := h.2.2.1 i
    obtain ⟨a, ha⟩ := mv_poly_local_bound C.Δ hβ he
    obtain ⟨b, hb⟩ := hN i
    refine ⟨|a| ^ N * b, ?_⟩
    filter_upwards [ha, hb, punctured_disk_root_topology.punctured_ball_in_punctured_nhds he h.1] with s hsa quadratic_form_bound_by_rank hs
    have h₁ : ratio_def C.Δ (C.p (σ i s)) ≤ |a| * ‖s‖ := by
      rw [punctured_disk_root_topology.parametrization_evaluation_identity h i hs, ratio_def, div_le_iff₀ (pow_pos (one_plus_sum_sq_norms_pos _) _), punctured_disk_root_topology.norm_sq_eq_2]
      refine hsa.trans ?_
      gcongr
      exact le_abs_self a
    calc _ ≤ (|a| * ‖s‖) ^ N * ‖f (σ i s)‖ := by
          gcongr
          exact ratio_nonneg _ _
      _ = |a| ^ N * (‖s‖ ^ N * ‖(f ∘ σ i) s‖) := by rw [mul_pow, mul_assoc, Function.comp_apply]
      _ ≤ _ := by gcongr
  exact bounded_implies_class hf hc

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.meromorphic_pole_approximation
