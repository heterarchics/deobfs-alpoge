module
public import Proofs.modular_assignment_setup
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Proofs.cone_evaluation_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem binomial_entropy_power_bound {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have im_lower_bound_relaxation : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hτ _
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have nonvanishing_log_representation : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    have hd : τ ^ (-(1 : ℝ) / 4) / Real.exp 1 ≤ τ ^ (-(1 : ℝ) / 4) / 2 :=
      div_le_div_of_nonneg_left hneg.le (by norm_num) he
    nlinarith
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    rw [im_lower_bound_relaxation]; nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by field_simp; ring
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa using this
  have h_ih_result_6 : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]; ring
  rw [h_ih_result_6]; linarith

theorem cubic_quartic_inequality {S τ' h : ℝ} (hS : 100 ≤ S) (h_tau0_nonneg : 0 ≤ τ') (hτ : τ' ≤ 5 * delta_i S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * sqrt_three_tau_power_plus_tau_h τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have cover_by_balls : S = u⁻¹ := by rw [hu, inv_inv]
  have h_bool_weight : τ' ≤ 5 * u ^ 20 := by simpa [delta_i, hu] using hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 20) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_tau0_nonneg h_bool_weight (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) * u ^ 15 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
        norm_num
      _ ≤ 5 * u ^ 15 := by
        gcongr
        calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 5 := Real.rpow_one 5
  have h_log_height_bound_2 : τ' * h ≤ 5 * u ^ 19 := by
    calc τ' * h ≤ 5 * u ^ 20 * S := mul_le_mul h_bool_weight hh hh₀ (by positivity)
      _ = 5 * u ^ 19 := by rw [cover_by_balls]; field_simp
  have eta_in_interval : u ^ 19 ≤ u ^ 15 / 5 := by
    have : u ^ 4 ≤ 1 / 5 := by
      calc u ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
        _ ≤ 1 / 5 := by norm_num
    have h_pow_le_4 : 0 < u ^ 15 := by positivity
    calc u ^ 19 = u ^ 15 * u ^ 4 := by ring
      _ ≤ u ^ 15 * (1 / 5) := by gcongr
      _ = u ^ 15 / 5 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := by nlinarith
  have hx0 : 0 ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h := by positivity
  have hk : sqrt_three_tau_power_plus_tau_h τ' h ≤ u ^ 6 / 4 := by
    rw [sqrt_three_tau_power_plus_tau_h, Real.sqrt_le_left]
    · have h3 : u ^ 3 ≤ 1 / 256 := by
        calc u ^ 3 ≤ (1 / 100) ^ 3 := by gcongr
          _ ≤ 1 / 256 := by norm_num
      calc 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := hx
        _ = 16 * u ^ 3 * u ^ 12 := by ring
        _ ≤ 16 * (1 / 256) * u ^ 12 := by gcongr
        _ = (u ^ 6 / 4) ^ 2 := by ring
    · positivity
  calc 4 * S * S * sqrt_three_tau_power_plus_tau_h τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [cover_by_balls]; field_simp

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.distance_bound_via_agreement (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    {ϱ : ℝ} (h_kernel_cond : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => E α o)
    (h_k_exists_3 : proper_analytic_action_data fun o α => E' α o) {τ' : ℝ} (h_tau0_nonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, probability_x (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.cone_module_from_family P n a E) (w.cone_module_from_family P n a E') ≤ 4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h τ' (n * Real.log P) := by
  have hu := (indep_pi_iff.1 hE).1
  have hu' := (indep_pi_iff.1 h_k_exists_3).1
  have log_height_bound_2 : ∀ α, dist (w.span_membership_set P n (a α) (E α)) (w.span_membership_set P n (a α) (E' α)) ≤
      4 * ϱ * sqrt_three_tau_power_plus_tau_h τ' (n * Real.log P) := by
    intro α
    have rho_pos_3 : 0 ≤ ϱ := le_trans (a α 0 0).2 (h_kernel_cond α 0 0)
    have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ' (n * Real.log P) := Real.sqrt_nonneg _
    unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
    split_ifs with h7
    · rw [(Core.core_map_is_isometry _).dist_eq]
      have hm := additive_combinatorics_sieve.Cone.cone_lipschitz_bound (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
        (fun μ _ => (Real.le_toNNReal_iff_coe_le rho_pos_3).2 (h_kernel_cond α 0 μ)) (hu α) (hu' α)
      rw [Real.coe_toNNReal _ rho_pos_3] at hm
      refine hm.trans ?_
      gcongr
      have hloc : Loc fun o => E α o - E' α o :=
        ((hu α).1.pair_height_add (hu' α).1).comp fun x : ZMod ((P : ℕ) ^ n) × ZMod ((P : ℕ) ^ n) => x.1 - x.2
      have hF := entropy_bound_by_cardinality hloc 0
      have hpr : (probability_x fun o => E α o - E' α o ≠ 0) = probability_x fun o => E α o ≠ E' α o :=
        independent_family_measure.probability_congr fun o => sub_ne_zero
      rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
      have h0 := independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 (fun o => E α o ≠ E' α o)
      have h1 := independent_family_measure.probability_at_most_one (fun o => E α o ≠ E' α o)
      have hb := binomial_entropy_power_bound h0 h1
      have hr : (probability_x fun o => E α o ≠ E' α o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow h0 (hτ α) (by norm_num)
      have hl : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
      rw [sqrt_three_tau_power_plus_tau_h]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
    · rw [dist_self]; positivity
  calc dist (w.cone_module_from_family P n a E) (w.cone_module_from_family P n a E')
      ≤ ∑ α ∈ Finset.univ, dist (w.span_membership_set P n (a α) (E α)) (w.span_membership_set P n (a α) (E' α)) := dist_weighted_avg_le_sum_dist _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * sqrt_three_tau_power_plus_tau_h τ' (n * Real.log P) := Finset.sum_le_sum fun α _ => log_height_bound_2 α
    _ = 4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h τ' (n * Real.log P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Family

theorem dist_bound_by_agreement_fraction {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} {Z Z' : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (h_tau0_nonneg : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : probability_x (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (gamma_condition W Z) (gamma_condition W Z') ≤ 2 * sqrt_three_tau_power_plus_tau_h τ' (Real.log N) := by
  have hq : ∀ {A B : saturation_set → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → probability_x (fun o => A o ≠ B o) ≤ τ' →
      H (pair_height_add A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N := by
    intro A B hA hB h_norm_convergence hAB
    have hf := entropy_difference_bound_probabilistic_independence_bounds hA hB h_norm_convergence
    have h0 := independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 (fun o => A o ≠ B o)
    have h1 := independent_family_measure.probability_at_most_one (fun o => A o ≠ B o)
    have hb := binomial_entropy_power_bound h0 h1
    have hr : (probability_x fun o => A o ≠ B o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hAB (by norm_num)
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right hAB hl]
  have hswap : H (pair_height_add Z' Z) = H (pair_height_add Z Z') := by
    apply le_antisymm
    · exact entropy_deterministic_map (one_point_weighted_sum_probabilistic_independence_bounds.pair_height_add hZ') fun ω ω' h => by
        simp only [pair_height_add, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · exact entropy_deterministic_map (hZ'.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds) fun ω ω' h => by
        simp only [pair_height_add, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h1 := hq one_point_weighted_sum_probabilistic_independence_bounds hZ' hN hτ
  have hτ' : probability_x (fun o => Z' o ≠ Z o) ≤ τ' := by
    rw [independent_family_measure.probability_congr fun o => ne_comm]; exact hτ
  have h2 := hq hZ' one_point_weighted_sum_probabilistic_independence_bounds hN' hτ'
  rw [hswap] at h2
  calc dist (gamma_condition W Z) (gamma_condition W Z') ≤ √(H (pair_height_add Z Z') - H Z') + √(H (pair_height_add Z Z') - H Z) := dist_W_triangle_bound one_point_weighted_sum_probabilistic_independence_bounds hZ'
    _ ≤ √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) + √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) :=
        add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    _ = 2 * sqrt_three_tau_power_plus_tau_h τ' (Real.log N) := by rw [sqrt_three_tau_power_plus_tau_h]; ring

end additive_combinatorics_sieve
