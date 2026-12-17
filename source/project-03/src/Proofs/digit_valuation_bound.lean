module

public import Proofs.nullstellensatz_modular_bound
import Proofs.witt_vector_norm_bounds
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem num_digits_mul_subadditive (x y : ℤ) : bounded_height_framework.negation_vector (x * y) ≤ bounded_height_framework.negation_vector x + bounded_height_framework.negation_vector y := by
  unfold bounded_height_framework.negation_vector
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem valuation_monotone_gaussian_theta_transformations_3 {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : implicit_function_data_gaussian_theta_transformations ι} {s s' : ℕ} (h : V.bounded_size_condition s) (hs : s ≤ s') : V.bounded_size_condition s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, fun i => ⟨(h.2.1 i).1.trans hs, fun a => ((h.2.1 i).2 a).trans hz⟩,
    h.2.2.1.trans hs, fun a => (h.2.2.2 a).trans hz⟩

theorem bounded_property_from_ideal_membership_alias : bounded_property_from_ideal_membership := by
  intro tower_fixed_subgroup J₀ hT hL ι κ _ _ _ ρ D N k n hρ total_deg_le_d h_tower_fixed hk transition_bound J z τ u γ M left_kernel_of_one_minus_eps hz norm_lt_rho hzu hγ hM
    h_mult_jacobian neg_vec_bound_3 H
  have hDz : eval z D ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_mult_jacobian
    exact hM h_mult_jacobian
  obtain ⟨V, hVs, prime_spec, h_prime_ideal_spec_2, last_component_4⟩ := hT ι κ ρ D N hρ total_deg_le_d h_tower_fixed z norm_lt_rho hDz
  set s := tower_fixed_subgroup N with hs
  have cone_bounded_complexity : V.bounded_size_condition (s + N + 1) := valuation_monotone_gaussian_theta_transformations_3 hVs (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_height_error_eq : (iterated_bound_formula tower_fixed_subgroup J₀ N n : ℝ) = J₀ (s + N + 1) n + 8 * ((s : ℝ) + 1) ^ 2 := by
    simp [iterated_bound_formula, hs]
  have j0_nontrivial : (0 : ℝ) ≤ J₀ (s + N + 1) n := Nat.cast_nonneg _
  have hJ₀ : (J₀ (s + N + 1) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) ^ 2 := by positivity
    linarith
  have cubic_bound : 8 * ((s : ℝ) + 1) ^ 2 ≤ J := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) cubic_bound
  have hzJ : ∀ l, bounded_height_framework.negation_vector (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 j_squared_eq_neg_one
    linarith [(hz l).1]
  have h_last_intro_3 : bounded_height_framework.negation_vector (eval z V.Δ) ≤ s * J := by
    have h := norm_set_witt_bounds.eval_bound_total_degree V.Δ z (J / 8) (by linarith) hzJ
    have nonvanishing_log_representation := norm_set_witt_bounds.coeff_sum_log_bound V.Δ s hVs.1 hVs.2.2.1 hVs.2.2.2
    have total_coeff_degree : (V.Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hVs.2.2.1
    have e1 : (V.Δ.totalDegree : ℝ) * (J / 8) ≤ s * (J / 8) :=
      mul_le_mul_of_nonneg_right total_coeff_degree (by linarith)
    have e2 : (s : ℝ) * (s + 1) ≤ s * (J / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      nlinarith
    nlinarith
  set k' := k + s with hk'
  set M' := M * eval z V.Δ with hM'
  have h_k_prime_eq : (k' : ℝ) = k + s := by rw [hk']; push_cast; ring
  have h_neg_vec_bound_6 : bounded_height_framework.negation_vector M' ≤ (k' : ℝ) * J := by
    have := num_digits_mul_subadditive M (eval z V.Δ)
    rw [h_k_prime_eq]
    nlinarith
  have hτ : ∀ l, bounded_height_framework.negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l =>
    ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  refine hL ι V (s + N + 1) k' n cone_bounded_complexity (by omega) (by omega) J z τ u γ M' hJ₀ hτ prime_spec hzu hγ
    (mul_ne_zero hM h_prime_ideal_spec_2) (dvd_mul_left _ _) h_neg_vec_bound_6 ?_
  intro p _ hp h_intro_63
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have h_mem_filter_snd : ¬ (p : ℤ) ∣ M := fun h => h_intro_63 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, symplectic_period_result, hPz, hPR⟩ := H p hkp h_mem_filter_snd
  have degree_le_2 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨P, R, norm_set_witt_bounds.norm_set_monotone_root_height_bounds_3 degree_le_2 hP1, norm_set_witt_bounds.norm_set_monotone_root_height_bounds_3 degree_le_2 hR1, symplectic_period_result, hPz,
    ?_⟩
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  obtain ⟨theta_diff_eq, hxu⟩ := hx
  have h_is_integral_23 : IsUnit (aeval x V.Δ) := WittVector.isUnit_of_coeff_zero_ne_zero _ hxu.ne_zero
  obtain ⟨h_aeval_zero_14, rep_zero_witness⟩ := last_component_4 (WittVector p S) x theta_diff_eq h_is_integral_23
  exact hPR S x h_aeval_zero_14 (rep_zero_witness.map (WittVector.constantCoeff (p := p) (R := S)))

end bounded_height_framework.gaussian_theta_transformations
