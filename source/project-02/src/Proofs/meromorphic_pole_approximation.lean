import Proofs.meromorphic_composition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.meromorphic_pole_approximation
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

section Linear
variable {X : Type} {τ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ}

theorem log_asymptotic_order_additive (hφ : log_growth_condition_height_bound_conjectures_3 τ φ a) (hψ : log_growth_condition_height_bound_conjectures_3 τ ψ b) : log_growth_condition_height_bound_conjectures_3 τ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨d, hd⟩ := hψ
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s hs hs'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hs hs'))
  congr 1
  rw [Pi.add_apply]
  ring

theorem approx_smul_valuation_power_properties (c : ℝ) (hφ : log_growth_condition_height_bound_conjectures_3 τ φ a) : log_growth_condition_height_bound_conjectures_3 τ (c • φ) (c * a) := by
  obtain ⟨d, hd⟩ := hφ
  refine ⟨|c| * d, ?_⟩
  filter_upwards [hd] with s hs
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

end Linear

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem approximation_integer_witness_for_bound (sh : covering_basic_properties) (hC : C.valid_branch_chart) (h : C.chart_parametrization_condition β e σ r) {B : X → ℝ}
    (hB : C.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) (i : Fin k) : ∃ a : ℤ, log_growth_condition_height_bound_conjectures_3 (σ i) B a := by
  obtain ⟨m, W, hW, hB⟩ := hB
  have sym_implies : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
    filter_upwards [image_validity_condition.punctured_ball_in_punctured_nhds (h.2.2.1 i).1 h.1] with s hs using ((h.2.2.1 i).2.2.2 s hs).1
  obtain ⟨a, c, hc⟩ := log_growth_bound_meromorphic (g := fun j => W j ∘ σ i)
    (fun j => meromorphic_at_composition sh hC h (hW j) i) (sym_implies.mono fun s hs => (hB _ hs).1)
  refine ⟨a, c, ?_⟩
  filter_upwards [sym_implies, hc] with s hs hs'
  rwa [(hB _ hs).2]

theorem approximation_integer_witness_for_valued (sh : covering_basic_properties) (hC : C.valid_branch_chart) (h : C.chart_parametrization_condition β e σ r) {φ : X → ℝ}
    (hφ : C.is_difference_of_basis_elements φ) (i : Fin k) : ∃ a : ℤ, log_growth_condition_height_bound_conjectures_3 (σ i) φ a := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨a, ha⟩ := approximation_integer_witness_for_bound sh hC h hB i
  obtain ⟨a', ha'⟩ := approximation_integer_witness_for_bound sh hC h hB' i
  refine ⟨a - a', ?_⟩
  simpa [sub_eq_add_neg] using log_asymptotic_order_additive ha (approx_smul_valuation_power_properties (-1) ha')

theorem approximation_real_witness_for_function (sh : covering_basic_properties) (hC : C.valid_branch_chart) (h : C.chart_parametrization_condition β e σ r) {φ : X → ℝ}
    (hφ : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (i : Fin k) : ∃ a, log_growth_condition_height_bound_conjectures_3 (σ i) φ a := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact (approximation_integer_witness_for_bound sh hC h hB i).elim fun a ha => ⟨a, ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add φ ψ _ _ hφ hψ => exact hφ.elim fun a ha => hψ.elim fun b hb => ⟨_, log_asymptotic_order_additive ha hb⟩
  | smul c φ _ hφ => exact hφ.elim fun a ha => ⟨_, approx_smul_valuation_power_properties c ha⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.meromorphic_pole_approximation
