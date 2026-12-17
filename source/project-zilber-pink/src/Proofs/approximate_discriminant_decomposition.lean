module
public import Proofs.cone_norm_expansion

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M)

theorem field_large_sieve_bound_2 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, measurable_bdd_above_on_Ico p γ → transcendence_setup_transcendence_approximation_main B γ (y v)) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bdd_above_on_Ico p (d v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0, (∀ v, measurable_bdd_above_on_Ico p (d' v)) ∧ (∀ v, measurable_bdd_above_on_Ico p (c' v)) ∧
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ δ * p ∧ |(c' v μ : ℝ) - c v μ| ≤ δ * p) ∧
      p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (d' v) v ⊞₂ V B (c' v)) ⊞₂ y v) s) ^ 2 =
        ∫ μ, cone_energy_form N d' c' μ ∂B.m + p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by
  classical
  choose h_step_fn nd h_kappa_eq_sum hd' using fun v => discrete_approximation_existence (hd v) hδ
  choose scaled_element implies_E h_obtained_15 hc' using fun v => discrete_approximation_existence (hc v) hδ
  let π : ℝ → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) := fun μ => (fun v => h_step_fn v μ, fun v => scaled_element v μ)
  have hπ : Measurable π := (Measurable.of_eval fun v => h_kappa_eq_sum v).prodMk (Measurable.of_eval fun v => h_obtained_15 v)
  let γ : (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ → ℝ≥0 := fun i =>
    (π ⁻¹' {i}).indicator Real.toNNReal
  have hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i) := fun i => measurable_bdd_above_on_Ico.identity_is_polynomial_growth.pred_dom_indicator (hπ (measurableSet_singleton i))
  have hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0 := by
    intro i j hij μ
    by_cases hμ : π μ = i
    · have hj : π μ ≠ j := hμ ▸ hij
      simp [γ, Set.indicator, hj]
    · simp [γ, Set.indicator, hμ]
  let S := (Fintype.piFinset fun v => Finset.range (nd v)) ×ˢ (Fintype.piFinset fun v => Finset.range (implies_E v))
  let a : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.1 v : ℝ≥0) * δ
  let b : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.2 v : ℝ≥0) * δ
  have complex_sign_to_zmod2 : ∀ (w : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0) v μ, π μ ∈ S →
      (∑ i ∈ S, w v i • γ i) μ = w v (π μ) * μ.toNNReal := by
    intro w v μ hS
    rw [Finset.sum_apply, Finset.sum_eq_single (π μ)]
    · simp [γ, Set.indicator]
    · intro i _ hi
      simp [γ, Set.indicator, Ne.symm hi]
    · exact fun h => absurd hS h
  refine ⟨fun v => ∑ i ∈ S, a v i • γ i, fun v => ∑ i ∈ S, b v i • γ i, fun v => summable_preserves_property_p γ hγ (a v) S,
    fun v => summable_preserves_property_p γ hγ (b v) S, ?_, cone_norm_expansion_general B N s hy γ (fun i => π ⁻¹' {i}) (fun i => rfl) hγ hdisj a b S⟩
  intro v μ hμ
  have hS : π μ ∈ S := by
    simp only [S, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun v => (hd' v μ hμ).1, fun v => (hc' v μ hμ).1⟩
  have hμ0 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ (by linarith [hμ.1])
  beta_reduce
  rw [complex_sign_to_zmod2 a v μ hS, complex_sign_to_zmod2 b v μ hS]
  simp only [a, b, π, NNReal.coe_mul, NNReal.coe_natCast, hμ0]
  exact ⟨by rw [abs_sub_comm]; exact (hd' v μ hμ).2, by rw [abs_sub_comm]; exact (hc' v μ hμ).2⟩

end additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
