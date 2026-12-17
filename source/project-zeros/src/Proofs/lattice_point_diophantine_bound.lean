module

public import Proofs.zeta_approximation_sieve
public import Proofs.predicate_height_bounds
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem lattice_point_counting_bound_diophantine_approximation_main_results {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)]
    (ha : e.parameter_constraints_modular_lift_approximations a q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) {t : ℝ≥0}
    {R' : ℕ} {y : approximation_data_field_sieve_construction w (Box q)} {R₁ D₁ h_height_bound_10 z S S₁ radius_val : ℝ} (hr : matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val)
    (hqa : ∀ α, Real.log (e.rescale_modulus a q α) ≤ z) (hz : 1 ≤ z) (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hσ1 : 1 ≤ Fintype.card σ)
    (hR : R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D₁ + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9)
    (h : shift_invariance_bounds (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.x_implies_M (ν v) y) R₁ D₁ h_height_bound_10) :
    shift_invariance_bounds (e.box_shift_injective_family hν wi t R' ha y) (R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D₁ + 10 * S₁ ^ 6 * Real.log S) (h_height_bound_10 + 20 * radius_val) := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.h_height_lower_bound_2
  have h_s1_nonneg : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have h_basic_open : 1 ≤ S₁ * radius_val := by
    have := hr.delta_lower_bound
    rw [div_le_iff₀ h_s1_nonneg] at this
    linarith
  have h_delta_nonneg_3 : 0 < radius_val := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.s_lower_bound_2])
  have log_s1_nonneg : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_s1_nonneg]
    linarith [Real.exp_one_lt_d9]
  set sg := Real.sqrt (Fintype.card σ * z) with hsg
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_sqrt_ge_one_4 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hsq : sg ^ 2 = (Fintype.card σ : ℝ) * z := Real.sq_sqrt (by linarith)
  have h_iterate_bound_11 : 1 ≤ sg := Real.one_le_sqrt.mpr h_sqrt_ge_one_4
  have h_sg_le_s1 : sg ≤ S₁ := by nlinarith
  have nonvanishing_log_representation : Real.log (sg / radius_val) ≤ 2 * Real.log S₁ := by
    have h1 : sg / radius_val ≤ S₁ * S₁ := by
      rw [div_le_iff₀ h_delta_nonneg_3]
      nlinarith
    calc Real.log (sg / radius_val) ≤ Real.log (S₁ * S₁) :=
          Real.log_le_log (div_pos (by linarith) h_delta_nonneg_3) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul h_s1_nonneg.ne' h_s1_nonneg.ne']; ring
  have hg : 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / radius_val)) + 1 ≤ 60 * sg * Real.log S₁ + 1 := by
    rw [NNReal.coe_one, mul_one]
    nlinarith
  have group_action_jet_smoothness : 1 ≤ sg * Real.log S₁ := by nlinarith
  have hcard : Real.log (Fintype.card (Box (e.rescale_modulus a q))) ≤ sg ^ 2 := by
    rw [hsq, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (e.rescale_modulus a q α))]
    calc ∑ α, Real.log (e.rescale_modulus a q α : ℝ) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqa α
      _ = (Fintype.card σ : ℝ) * z := by simp [Finset.sum_const, Finset.card_univ]
  have h_p_divides : ∀ {Φ : Type} [Fintype Φ] (φ : Box (e.rescale_modulus a q) → Φ) (X : product_finite_type → Box (e.rescale_modulus a q)), uniform_random_variable X →
      H (fun o => φ (X o)) ≤ sg ^ 2 := fun φ X hX =>
    (entropy_decomposition_determinant.probabilistic_independence_bounds.entropy_deterministic_map hX.1 fun ω ω' h => by rw [h]).trans
      ((additive_combinatorics_sieve.entropy_upper_bound_log_card hX.1).trans hcard)
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by rw [NNReal.coe_one]; linarith
  set g := 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / radius_val)) + 1 with g_def
  have h_submodule_result_2 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h1 := predicate_preserved_under_map (e.box_lifting_is_valid ha wi) h
  have h2 := predicate_compose_map_bound hr 1 hρ (e.inverse_sign_indicator a wi) h_iterate_bound_11 h_sg_le_s1 (h_p_divides _) (by linarith) (by linarith) h1
  have h3 := predicate_compose_map_bound hr 1 hρ e.zero_at_special_indices h_iterate_bound_11 h_sg_le_s1 (h_p_divides _) (by linarith) (by linarith) h2
  have h4 := predicate_compose_map_bound hr 1 hρ e.lower_bound_function h_iterate_bound_11 h_sg_le_s1 (h_p_divides _) (by linarith) (by linarith) h3
  have h5 := predicate_theta_transform_bound hr 1 hρ h_iterate_bound_11 h_sg_le_s1 hcard (by linarith) (by linarith) (by linarith) h4
  refine predicate_monotone_upper_predicate_height_bounds h5 (by linarith) (by linarith) ?_
  rw [NNReal.coe_one]
  linarith

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
