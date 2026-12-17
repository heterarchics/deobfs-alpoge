import Proofs.flat_solution_system
import Proofs.log_norm_house_bounds
import Proofs.minkowski_bound_hypotheses

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module
open bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds.injective_mapping_existence (place_bounded_by_house house_bound_by_placewise_bound house_bound_lift_growth)

namespace exp_poslog_bound

private lemma le_exp_posLog_exp_poslog_bound {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.posLog x) := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

end exp_poslog_bound

open exp_poslog_bound in
theorem flat_condition_b_holds : flat_condition_b := by
  intro destructured_hyp F _ _ Φ _ y u N b hu hb
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have corollary_Q : 0 ≤ (Fintype.card Φ : ℝ) * b := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨f⟩⟩
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h0 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (y f : F)) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have h1 := hb f
      exact le_of_mul_le_mul_left (by linarith : finrank ℚ F * (0 : ℝ) ≤ finrank ℚ F * b) hd
  set A : ℝ := log_house u + Fintype.card Φ * b with ha_def_2
  have hA : 0 ≤ A := add_nonneg (height_bound_monomial_system.height_nonneg_number_field_approximation_and_witt_vectors_2 u) corollary_Q
  set s : InfinitePlace F → ℝ := fun w => ∑ f, Real.posLog (w (y f : F)) with h_sigma_over_sqrt_m
  have hs : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun f _ => Real.posLog_nonneg
  set padic_definable_families : InfinitePlace F → ℝ := fun w => Real.exp (A - s w)
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have h_nonzero_conductor : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * s w ≤ Fintype.card Φ * (finrank ℚ F * b) := by
    simp only [h_sigma_over_sqrt_m, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _f : Φ, finrank ℚ F * b := Finset.sum_le_sum fun f _ => hb f
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, padic_definable_families w ^ w.mult := by
    have e : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
      rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have exp_nilpotent_intertiner : ∏ w : InfinitePlace F, padic_definable_families w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul]
    have h_linear_map_2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w) =
        finrank ℚ F * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * s w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor]
    rw [e, exp_nilpotent_intertiner, h_linear_map_2]
    calc ∏ w : InfinitePlace F, w (u : F) ^ w.mult ≤ ∏ w : InfinitePlace F, Real.exp (log_house u) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _) fun w _ => ?_
          refine pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) ?_ _
          rw [log_house, Real.exp_log (lt_max_of_lt_left one_pos)]
          exact (place_bounded_by_house w _).trans (le_max_right _ _)
      _ = Real.exp (finrank ℚ F * log_house u) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : finrank ℚ F * A = finrank ℚ F * log_house u + Fintype.card Φ * (finrank ℚ F * b) := by
            rw [ha_def_2]; ring
          linarith
  obtain ⟨t, ht, h_approx_bound_7⟩ := destructured_hyp F I padic_definable_families hI0 (fun w => Real.exp_pos _) hnorm (mixedEmbedding F (-(N : F)))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp ht
  set a : 𝓞 F := (N : 𝓞 F) + c * u
  have hw : ∀ w : InfinitePlace F, w (a : F) ≤ approximation_constant F * padic_definable_families w := by
    intro w
    have h := h_approx_bound_7 w
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
    have e : (a : F) = -(-(N : F) - c • (u : F)) := by
      rw [Algebra.smul_def]
      change algebraMap (𝓞 F) F ((N : 𝓞 F) + c * u) =
        -(-(N : F) - algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F u)
      rw [map_add, map_mul, map_intCast]
      ring
    calc w (a : F) = w (-(N : F) - c • (u : F)) := by rw [e]; exact w.1.map_neg _
      _ ≤ _ := h
  obtain ⟨-, d_pow_ineq, -⟩ := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F
  have hμ : 0 < approximation_constant F := by linarith
  have hB1 : 1 ≤ approximation_constant F * Real.exp A := by
    have : 1 ≤ Real.exp A := Real.one_le_exp hA
    nlinarith
  have nonvanishing_log_representation : Real.log (approximation_constant F * Real.exp A) ≤ log_house u + Fintype.card Φ * b + Real.log (3 * approximation_constant F) := by
    rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (approximation_constant F) ≤ Real.log (3 * approximation_constant F) := Real.log_le_log hμ (by linarith)
    linarith
  have h_beta_nat_multiple : ∀ w, padic_definable_families w ≤ Real.exp A := fun w => Real.exp_le_exp.mpr (by linarith [hs w])
  refine ⟨c, ?_, fun f => ?_⟩
  · refine (house_bound_lift_growth hB1 (house_bound_by_placewise_bound fun w => ?_)).trans nonvanishing_log_representation
    exact (hw w).trans (mul_le_mul_of_nonneg_left (h_beta_nat_multiple w) hμ.le)
  · refine (house_bound_lift_growth hB1 (house_bound_by_placewise_bound fun w => ?_)).trans nonvanishing_log_representation
    have e : ((a * y f : 𝓞 F) : F) = (a : F) * (y f : F) := by push_cast; ring
    rw [e, map_mul]
    have hy0 : 0 ≤ w (y f : F) := AbsoluteValue.nonneg _ _
    have approximation_bound_transfer : Real.posLog (w (y f : F)) ≤ s w :=
      Finset.single_le_sum (f := fun g => Real.posLog (w (y g : F))) (fun g _ => Real.posLog_nonneg)
        (Finset.mem_univ f)
    have h1 : padic_definable_families w * w (y f : F) ≤ Real.exp A := by
      calc padic_definable_families w * w (y f : F) ≤ Real.exp (A - Real.posLog (w (y f : F))) * Real.exp (Real.posLog (w (y f : F))) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (le_exp_posLog_exp_poslog_bound hy0) hy0 (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; ring_nf
    calc w (a : F) * w (y f : F) ≤ approximation_constant F * padic_definable_families w * w (y f : F) :=
          mul_le_mul_of_nonneg_right (hw w) hy0
      _ = approximation_constant F * (padic_definable_families w * w (y f : F)) := by ring
      _ ≤ approximation_constant F * Real.exp A := mul_le_mul_of_nonneg_left h1 hμ.le

end bounded_height_framework.Flat
