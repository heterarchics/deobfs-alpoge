module
public import Proofs.decomposition_strategy_data
import Proofs.weighted_integral_cone
import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

namespace box_functional_squared_bounds

theorem log_geq_one_for_large_T {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem exists_log_between_powers {T : ℝ} (hT : 100 ≤ T)
    (sieve_card_bound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have valuation_subring_integral : 0 < T := by linarith
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have h_lo_nonneg_2 : 0 ≤ lo := Real.rpow_nonneg valuation_subring_integral.le _
  have hL := log_geq_one_for_large_T hT
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp h_lo_nonneg_2
  have integral_valued_implies_bounded_denominator : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have norm_inv_two_rat_le_one : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  have zero_character_bounded_denominator : (0 : ℝ) < (⌈Real.exp lo⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (he1.trans integral_valued_implies_bounded_denominator)
  refine ⟨⌈Real.exp lo⌉₊, by exact_mod_cast zero_character_bounded_denominator, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (⌈Real.exp lo⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos lo) integral_valued_implies_bounded_denominator
  · have h2_applied : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (⌈Real.exp lo⌉₊ : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    have h3 : Real.log (⌈Real.exp lo⌉₊ : ℝ)    ≤ lo + 1 :=
      (Real.log_le_log zero_character_bounded_denominator hle).trans (Real.log_exp _).le
    linarith

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem squared_Y_bound (hT : sieve_condition sc) {Q r : ℕ} [NeZero Q] [NeZero r]
    {top a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ)
    {ζ : structure_with_cell_distance_bound w sc r a} (hζ : approximation_structure_zmod_equidistribution_main ζ) {X : product_finite_type → ZMod r} (hX : uniform_random_variable X) :
    norm_from_origin (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.lo_bounded_by_Y⟩
  have hg : weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := (self_bound_by_log ha h1 h_r_bound_le_qy hs).trans hT.2.1
  have hn := (abs_le.mp (hζ.sq_norm_eq_integral_sq X hX)).2
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

end box_functional_squared_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem Y_bound_by_T_power (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {ζ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g)} (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
    {Z : product_finite_type → ZMod q} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    norm_from_origin (ζ.Y Z) ≤ 10 * sc.T ^ (1 / 2000 : ℝ) := by
  have hT := H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  obtain ⟨Q, h_log_height_nonneg_2, hq_bound, h_log_bound_24⟩ := box_functional_squared_bounds.exists_log_between_powers h_sc_lower_bound H.beta_T_bounds
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  obtain ⟨J⟩ := (H.theorem_sieve_with_prime_q0 top H.iterative_join.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q hq_bound h_log_bound_24
  have hle : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    have h := H.le_top j μ
    have hg := H.g_le_b j μ
    show p j μ + (1 - lam) * g j μ ≤ top j μ
    exact le_trans (by gcongr) h
  have hm : ∀ m, Measurable ((p + (1 - lam) • g) m) := fun m => by
    have h := (H.iterative_join.1.1 m).add ((H.iterative_join.2.1.1 m).const_smul (1 - lam))
    exact h
  have hn := box_functional_squared_bounds.squared_Y_bound hT J hm hle hζ one_point_weighted_sum_probabilistic_independence_bounds
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg valuation_subring_integral.le _
  have hss : s ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h0 : 0 ≤ norm_from_origin (ζ.Y Z) := dist_nonneg
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self (by positivity) hc
  nlinarith

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
