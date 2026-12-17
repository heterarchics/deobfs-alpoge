module
public import Proofs.sieve_parameter_context

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem parameter_constraints_main_result_estimates.mono {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (h : parameter_constraints_main_result_estimates c' sc g) : parameter_constraints_main_result_estimates c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, k_eta_bound, h_bound_114, term_sytkvn, h_beta_lattice, hlo, volume_real_thin_eq, hY⟩ := h
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have house_pow_le_pow_house : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx_3 hcc
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_bound_114
    nlinarith
  have c_power_form : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_product_ge_one hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos house_pow_le_pow_house), hτ⟩, hK, k_eta_bound, le_trans house_pow_le_pow_house h_bound_114, le_trans c_power_form term_sytkvn,
    le_trans c_power_form h_beta_lattice, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos house_pow_le_pow_house
  nlinarith

theorem parameter_constraints_main_result_estimates.property_invariant_under_params {c : ℕ} {sc sc₁ : sieve_parameter_context} {g : Parameters} (h : parameter_constraints_main_result_estimates c sc g) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y) :
    parameter_constraints_main_result_estimates c sc₁ g := by
  unfold parameter_constraints_main_result_estimates field_setup at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem multi_sieve_quality.s_nonneg (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.field_sieve_data sc (q α) (a α)} {R D ε : ℝ}
    (h : w.multi_sieve_quality J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := setup_instance_with_nezero_nat (∀ α, ZMod (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (entropy_structure.D_nonneg_witness_weighted_valuation w.d hy.fin) hy.ht

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    (h : a = b) : ∃ J' : w.field_sieve_data sc q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem multi_sieve_quality.Y_invariant (w : main_construction_data_additive_combinatorics_sieve) {sc sc' : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.field_sieve_data sc (q α) (a α)}
    {J' : ∀ α, w.field_sieve_data sc' (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.multi_sieve_quality J R D ε) :
    w.multi_sieve_quality J' R D ε := by
  intro X hX
  have e : w.multi_sieve_apply J' X = w.multi_sieve_apply J X := by
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, h]
  rw [e]
  exact hP X hX

end additive_combinatorics_sieve
