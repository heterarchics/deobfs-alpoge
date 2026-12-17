module
public import Proofs.bilinear_form_log_bound
public import Proofs.conditional_expectation_truncation
public import Proofs.measurable_normalize_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.cone_orthogonality_norms
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

theorem orthogonality_linear_combination {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂)) (c : ZMod p)
    {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    inner_product_form (D.filter_set_def γ fun ω => e₁ ω + c * e₂ ω) (D.filter_set_def γ' e₂) = 0 := by
  obtain ⟨B, -, hl⟩ := truncation_partition_and_conditional_expectation.exists_bilinear_form_with_log_bound D he
  have h := lipschitz_homomorphism_fiber_function.inner_product_vv_same_diff B hγ hγ' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hγ).1, (hl γ' hγ').2] at h
  rw [h]
  simp

theorem single_update_comb_eq {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂)) (c : ZMod p) :
    uniform_random_variable (shifted_pair (fun ω => e₁ ω + c * e₂ ω) e₂) :=
  he.add_shift fun x => c * x

theorem cone_inner_product_integral_formula {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂)) (c : ZMod p)
    {γ γ' h_bounded_meas : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (h_meas_bdd_above_2 : measurable_bdd_above_on_Ico p h_bounded_meas) :
    inner_product_form (D.filter_set_def γ fun ω => e₁ ω + c * e₂ ω)
                        ((D.filter_set_def γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.filter_set_def h_bounded_meas e₂) =
      ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  have hu := single_update_comb_eq he c
  obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.vec_pair
  have h1 := hmem γ 0 hγ
  have h2 := hmem γ' 0 hγ'
  have h3 := hmem h_bounded_meas 1 h_meas_bdd_above_2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
  rw [hK.add _ h2 _ h3 _ h1, D.invariant_x hγ hγ' hu.fst_2, orthogonality_linear_combination D he c hγ h_meas_bdd_above_2, add_zero]

theorem cone_norm_squared_additivity {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂)) (c : ZMod p)
    {γ' h_bounded_meas : ℝ → ℝ≥0} (hγ' : measurable_bdd_above_on_Ico p γ') (h_meas_bdd_above_2 : measurable_bdd_above_on_Ico p h_bounded_meas) :
    norm_from_origin ((D.filter_set_def γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.filter_set_def h_bounded_meas e₂) ^ 2 =
      ∫ μ, (γ' μ : ℝ) ^ 2 ∂D.m + ∫ μ, (h_bounded_meas μ : ℝ) ^ 2 ∂D.m := by
  have hu := single_update_comb_eq he c
  rw [norm_sq_expansion, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, D.invariant_x hγ' hγ' hu.fst_2, D.invariant_x h_meas_bdd_above_2 h_meas_bdd_above_2 hu.snd,
    orthogonality_linear_combination D he c hγ' h_meas_bdd_above_2]
  simp only [sq, mul_zero, add_zero]

end additive_combinatorics_sieve.cone_orthogonality_norms
