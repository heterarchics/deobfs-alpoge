module
public import Proofs.value_truncation_partition
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props
public import Proofs.convolution_shift_compat
public import Proofs.binomial_approximation_data

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.truncation_partition_and_conditional_expectation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

theorem one_point_zmod_property (v : OnePoint (ZMod p)) : support_bounded_by_range_probabilistic_independence_bounds_3 p 2 (one_point_to_finsupp v) := by
  intro i hi
  cases v with
  | infty =>
    have := Finsupp.support_single_subset hi
    simp_all
  | coe c =>
    have h := Finsupp.support_add hi
    rcases Finset.mem_union.1 h with h | h
    · have := Finsupp.support_single_subset h
      simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h)
      simp_all

theorem exists_bilinear_form_with_log_bound {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂)) :
    ∃ B : admissible_data_probabilistic_independence_bounds p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, measurable_bdd_above_on_Ico p γ → (∀ c : ZMod p, lipschitz_homomorphism_fiber_function.integral_step_def B γ c = D.filter_set_def γ fun ω => e₁ ω + c * e₂ ω) ∧
        lipschitz_homomorphism_fiber_function.integral_step_def B γ OnePoint.infty = D.filter_set_def γ e₂ := by
  set E : Fin 2 → product_finite_type → ZMod p := ![e₁, e₂] with h_e_def_3
  have hE : uniform_random_variable fun ω α => E α ω := by
    have h := he.comp (equiv_is_valid (finTwoArrowEquiv (ZMod p)).symm)
    convert h using 1
    funext ω α
    fin_cases α <;> simp [h_e_def_3, finTwoArrowEquiv]
  obtain ⟨closed_ball_in_X, h_degree_bound_10⟩ := uniform_random_variable.exists_basis_x hE
  obtain ⟨B, b_le_approximation, hF, -, -⟩ := D.exists_base_prime_decomposition hE h_degree_bound_10
  refine ⟨B, by rw [b_le_approximation]; exact D.measure_properties_quadratic_form_energy_orthogonality_3.2.2, fun γ hγ => ⟨fun c => ?_, ?_⟩⟩
  · rw [lipschitz_homomorphism_fiber_function.integral_step_def, hF γ _ hγ (one_point_embedding_nonzero _) (one_point_zmod_property _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, one_point_to_finsupp, e, h_e_def_3, Finsupp.single_apply]
  · rw [lipschitz_homomorphism_fiber_function.integral_step_def, hF γ _ hγ (one_point_embedding_nonzero _) (one_point_zmod_property _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, one_point_to_finsupp, e, h_e_def_3, Finsupp.single_apply]

theorem dist_bound_log_p {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_f_vanishes : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e₁ e₂))
    (s : ℤ) :
    dist (one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k) (fun v => D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.filter_set_def (f - upper_bound_function_additive_combinatorics_sieve k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p := by
  obtain ⟨B, hm, hl⟩ := exists_bilinear_form_with_log_bound D he
  have hc : Function.Injective fun i : Fin k => ((symmetry_extension.slope_at_prime k i : ℤ) : ZMod p) :=
    symmetry_extension.fin_to_rat_injective (ZMod p) p hkp
  have hN : (canonical_submodule_pair.threshold_Y_S p (symmetry_extension.slope_at_prime k)).card = k := canonical_submodule_pair.three_elements_card hc
  have nonvanishing_jac : one_point_weighted_sum_probabilistic_independence_bounds p (symmetry_extension.slope_at_prime k) (fun v => D.filter_set_def f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s =
      fibonacci_map_zmod_p p (canonical_submodule_pair.threshold_Y_S p (symmetry_extension.slope_at_prime k)) (lipschitz_homomorphism_fiber_function.integral_step_def B f) (canonical_submodule_pair.slope_at_prime p s) := by
    apply canonical_submodule_pair.eval_eq_image_sum_mod_p
    intro i
    show lipschitz_homomorphism_fiber_function.integral_step_def B f ((((symmetry_extension.slope_at_prime k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
    rw [(hl f hf).1]
    congr 1
    funext ω
    simp only [symmetry_extension.slope_at_prime]
    push_cast
    ring
  rw [nonvanishing_jac, ← (hl _ (conditional_expectation_preserves_integrability k hf)).1, ← (hl _ (residual_preserves_integrability k hf)).2]
  have h := opaque_sum_approximation_bound_general B (canonical_submodule_pair.threshold_Y_S p (symmetry_extension.slope_at_prime k)) (by omega) (s : ZMod p) hm hf hfμ hhi h_f_vanishes
  rw [hN] at h
  exact h

end additive_combinatorics_sieve.truncation_partition_and_conditional_expectation
