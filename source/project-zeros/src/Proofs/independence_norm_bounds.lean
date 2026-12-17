module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.cone_tendsto_product_dist
import Proofs.event_probability_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace independence_norm_misc

theorem dense_map_preserves_approx {Γ Δ : Type} {Y : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : measurable_wrt Y Z) {y : w.A.M.F} (hy : stabilizer_of_coloring Y y) :
    stabilizer_of_coloring Z y := by
  intro r hr
  apply hy r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem holds_for_zero_good_regime_eventual_bounds {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : w.A.M.F) := fun r _ => smul_zero_eq_zero_indexed_family_kernel_3 r

theorem norm_subadditive_norm_group_action_properties (u v : w.A.M.F) : norm_from_origin (u ⊞₂ v) ≤ norm_from_origin u + norm_from_origin v := by
  have h := op_lipschitz u v 0 0
  rw [op_zero_right] at h
  exact h

theorem small (T e : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) :
    100 * e * T ≤ 1 ∧ 100 * e * T + 3 * √T / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  set u := T ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos valuation_subring_integral _
  have find_greatest_le_six : u ^ 6 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_pow_cancel : 1000 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 6 < 1000 ^ 6 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have one_le_pow_eighteen : (1000 : ℝ) ^ 6 ≤ 10 ^ 5000 :=
      calc (1000 : ℝ) ^ 6 = 10 ^ 18 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 5000 ≤ u ^ 6 := find_greatest_le_six ▸ hT
    exact absurd (h1.trans_le (one_le_pow_eighteen.trans reduction_coordinate_height_dichotomy)) (lt_irrefl _)
  have hsq : √T = u ^ 3 := by
    rw [← find_greatest_le_six, show u ^ 6 = (u ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h_sum_bound_3 : T ^ (-((1 / 3 : ℝ) ^ 1)) = (u ^ 2)⁻¹ := by
    rw [show ((1 / 3 : ℝ)) ^ 1 = 1 / 3 by norm_num, Real.rpow_neg valuation_subring_integral.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have coroot_commutes_with_other_e : T ^ (-20 : ℝ) = (u ^ 120)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  rw [coroot_commutes_with_other_e] at he
  rw [h_sum_bound_3, hsq, ← find_greatest_le_six]
  have hu1 : (1 : ℝ) ≤ u := le_trans (by norm_num) h_pow_cancel
  have eval_sum_result : u ^ 10 ≤ u ^ 120 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_sub_ne_zero : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 120 := by
    have : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 6 * (u * u ^ 3) := by gcongr
    nlinarith [show u ^ 6 * (u * u ^ 3) = u ^ 10 by ring]
  have hA : e * u ^ 6 ≤ (1000 * u ^ 3)⁻¹ := by
    calc e * u ^ 6 ≤ (u ^ 120)⁻¹ * u ^ 6 := by gcongr
      _ ≤ (1000 * u ^ 3)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
  have hB : 3 * u ^ 3 / u ^ 6 = 3 * (u ^ 3)⁻¹ := by
    field_simp
  have hC : (u ^ 3)⁻¹ ≤ (u ^ 2)⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu0 2]
  have hD : (1000 * u ^ 3)⁻¹ = (u ^ 3)⁻¹ / 1000 := by
    field_simp
  rw [hD] at hA
  have h2 : 0 ≤ (u ^ 2)⁻¹ := by positivity
  constructor
  · have : (u ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    nlinarith
  · rw [hB]
    nlinarith

theorem root_le_half_for_large_T {T : ℝ} (h_sc_lower_bound : (100 : ℝ) ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T / 2 := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) h_sc_lower_bound
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs := Real.sq_sqrt valuation_subring_integral.le
  have hs0 := Real.sqrt_nonneg T
  have h2 : 2 ≤ √T := by
    by_contra norm_inv_two_complex_le_one
    push_neg at norm_inv_two_complex_le_one
    have h4 := mul_lt_mul'' norm_inv_two_complex_le_one norm_inv_two_complex_le_one hs0 hs0
    have h5 : √T ^ 2 < 4 := by rw [sq]; linarith
    rw [hs] at h5
    linarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2)]

theorem prod_sum_2 {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k} (hX : mutually_independent set_mapped_x)
    {x x' : κ → w.A.M.F} (hx : ∀ k, x k ∈ zero_valued_set w.A (set_mapped_x k)) (hx' : ∀ k, x' k ∈ zero_valued_set w.A (set_mapped_x k)) :
    inner_product_form (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') = ∑ k, inner_product_form (x k) (x' k) := by
  obtain ⟨-, -, hip, -⟩ := full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (Z' := fun _ : product_finite_type => ()) hX
    (modular_update_probability.indep_trivial (Loc.iInf_mem_x hX.1)) (fun k => admissible_set_property w.A (set_mapped_x k))
    (fun k y hy => ⟨zero_norm_implies_special_property hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (holds_for_zero_good_regime_eventual_bounds (w := w) _) (holds_for_zero_good_regime_eventual_bounds (w := w) _)
  simpa using hip

theorem sqrt_le_self_nat (N : ℕ) : √(N : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    have hs := Real.sq_sqrt (le_trans zero_le_one h1)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith

end independence_norm_misc

end spectral_character_approximation.zmod_equidistribution_main

