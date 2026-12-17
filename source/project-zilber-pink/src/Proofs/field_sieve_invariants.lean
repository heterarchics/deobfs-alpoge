module
public import Proofs.field_approximation_condition
public import Proofs.sieve_quality_invariants

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_construction_data_additive_combinatorics_sieve

theorem full_approximation_property_field_sieve_construction.mono (w : main_construction_data_additive_combinatorics_sieve L) {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (h : w.full_approximation_property_field_sieve_construction c' sc g) :
    w.full_approximation_property_field_sieve_construction c sc g := by
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  exact ⟨additive_combinatorics_sieve.parameter_constraints_main_result_estimates.mono hcc h.1, scaled_approximation_condition_field_sieve_construction.property_downward_in_c w h.2 analytic_approx_3 hcc⟩

theorem full_approximation_property_field_sieve_construction.property_invariant_under_params (w : main_construction_data_additive_combinatorics_sieve L) {c : ℕ} {sc sc₁ : sieve_parameter_context} {g : Parameters} (h : w.full_approximation_property_field_sieve_construction c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.full_approximation_property_field_sieve_construction c sc₁ g := by
  unfold main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction parameter_constraints_main_result_estimates field_setup at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem field_sieve_data.replace_function_preserves_Y (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q a) (h : a = b) : ∃ J' : w.field_sieve_data sc β q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

end main_construction_data_additive_combinatorics_sieve

theorem multi_sieve_quality.s_nonneg (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.field_sieve_data sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.multi_sieve_quality J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := setup_instance_with_nezero_nat (∀ α, uniform_ball w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (Ext.functional_nonneg _ hy.fin) hy.ht

theorem multi_sieve_quality.Y_invariant (w : main_construction_data_additive_combinatorics_sieve L) {sc sc' : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.field_sieve_data sc β (q α) (a α)}
    {J' : ∀ α, w.field_sieve_data sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.multi_sieve_quality J R D ε) :
    w.multi_sieve_quality J' R D ε := by
  intro X hX
  have e : w.multi_sieve_apply J' X = w.multi_sieve_apply J X := by
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, h]
  rw [e]
  exact hP X hX

end additive_combinatorics_sieve.Field.field_galois_approximation
