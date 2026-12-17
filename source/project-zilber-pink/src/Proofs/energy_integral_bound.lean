module
public import Proofs.langlands_sieve_indicators

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve

open additive_combinatorics_sieve.CoefficientData

section
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ}

theorem function_bounded_zero_one (A α : ℕ) (x : ℝ) : 0 ≤ orbit_set_def A α x ∧ orbit_set_def A α x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem function_at_zero_is_zero (A α : ℕ) : orbit_set_def A α 0 = 0 := by
  unfold orbit_set_def
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem weight_positive_additive_combinatorics_sieve (g : Parameters) (L : ℕ) : 0 < g.beta_times_exponential L := by
  unfold Parameters.beta_times_exponential Parameters.exponential_eta
  exact mul_pos g.beta_pos_x (Real.exp_pos _)

theorem integral_lower_bound_additive_combinatorics_sieve (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA commuting_subalgebra_def)
    (α a : Fin (2 ^ h)) :
    tree_integral_energy hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.beta_times_exponential L),
      (orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj := weight_positive_additive_combinatorics_sieve g L
  set Q : ℝ → ℝ := fun μ => (orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a 0 μ : ℝ) -
      ((make_tile hT α a α.isLt).truncated_indicator_sum (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have exponential_inverse_for_level_two : 2 ≤ m := by
    have reduction_coordinate_height_dichotomy := hR.m_ge
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) reduction_coordinate_height_dichotomy
    exact_mod_cast this
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.ell_lower_bound_2
  have h_wd_eq : 0 < wd := hT.positivity_entropy_determinant_bounds
  have diag_conjugator_low_eigenvalue : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.beta_times_exponential L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.beta_times_exponential L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases log_height_bound_4 : g.beta_times_exponential L < μ
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 log_height_bound_4)]
      · rw [Set.indicator_of_notMem (fun h' => log_height_bound_4 (Set.mem_Ioi.1 h'))]
        simp only [hF]
        rw [approximation_agrees_on_small_mu hR hT hE α a 0 hμ (not_lt.1 log_height_bound_4)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have h_q_zero_outside : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, weight_function_vanishes exponential_inverse_for_level_two hℓ h_wd_eq h1, function_at_zero_is_zero, if_neg h2]
    simp
  have h_measurable_2 : Measurable Q := by
    have hφ := weight_function_measurable g L m ℓ wd
    have h_extra_37 : Measurable fun μ => orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g L m ℓ wd μ) := by
      unfold orbit_set_def
      fun_prop
    have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact ((h_extra_37.sub hind).pow_const 2).div measurable_id
  have h_val_le_one : IntegrableOn Q (Set.Ioi (g.beta_times_exponential L)) := by
    have has_fderiv_proj : g.beta_times_exponential L ≤ R := by
      have e1 : g.beta_times_exponential L ≤ 2 * ((m : ℝ) * wd) := by
        have hw := hR.h_eta_bound_5
        have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
        have e0 : g.beta_times_exponential L ≤ wd := le_trans (le_mul_of_one_le_right hj.le hp) hw
        nlinarith
      exact le_trans e1 (le_max_left _ _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi has_fderiv_proj]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := (g.beta_times_exponential L)⁻¹) ?_ h_measurable_2.aestronglyMeasurable ?_
      · rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
        have hμ0 : 0 < μ := lt_trans hj hμ.1
        have hl := function_bounded_zero_one (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g L m ℓ wd μ)
        have hsq : (orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g L m ℓ wd μ) -
            if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤ 1 := by
          split_ifs <;> nlinarith [hl.1, hl.2]
        have h_intro_52 : 0 ≤ Q μ := div_nonneg (sq_nonneg _) hμ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg h_intro_52]
        calc Q μ ≤ 1 / μ := div_le_div_of_nonneg_right hsq hμ0.le
          _ ≤ (g.beta_times_exponential L)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hj hμ.1.le
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (h_q_zero_outside μ hμ).symm) measurableSet_Ioi
  rw [show tree_integral_energy hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, diag_conjugator_low_eigenvalue]
  refine integral_mono_of_nonneg ?_ h_val_le_one ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (lt_trans hj hμ).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ
    exact div_le_div_of_nonneg_right (approximation_error_bound_d0_large_mu hR hT hE α a hμ) hμ0.le

theorem energy_bound_inequality_additive_combinatorics_sieve (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.beta_times_exponential L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.bound_A_jR_ge_R
  have hA2 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR.infl_bound_via_A
  have hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹ := hR.eta_bound_5
  have h_cc_nonzero : 0 < g.η := g.h_eta_pos_3
  have hX : Real.log ((m : ℝ) * wd / g.beta_times_exponential L) ≤ (m : ℝ) / 24 := hR.log_bound_under_hypothesis
  have im_lower_bound_relaxation : (2 : ℝ) ≤ (m : ℝ) ^ 34 :=
    le_trans (le_trans (by norm_num) hm) (le_self_pow₀ (by linarith) (by norm_num))
  have house_pow_le_pow_house : 2 * (m : ℝ) ^ 6 * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have e : (m : ℝ) ^ 40 = (m : ℝ) ^ 34 * (m : ℝ) ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right im_lower_bound_relaxation (by positivity)
  have exponential_inverse_for_level_two : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ h := hA
  generalize (2 : ℝ) ^ h = A at *
  generalize Real.log ((m : ℝ) * wd / g.beta_times_exponential L) = X at *
  have h_num_ne_zero : 0 < A := lt_of_lt_of_le (by positivity) hA
  have eta_sq_eq_sum : A * g.η ≤ 1 :=
    le_trans (mul_le_mul hA2 hη h_cc_nonzero.le (by positivity)) house_pow_le_pow_house
  have h_eta_nonneg_3 : 0 ≤ A * g.η := by positivity
  have h1 : A * g.η * ((m : ℝ) / 8 + 3) ≤ (m : ℝ) / 8 + 3 := by
    have : 0 ≤ (m : ℝ) / 8 + 3 := by positivity
    nlinarith
  have hXm : (m : ℝ) * (X + 1) ≤ m * ((m : ℝ) / 24 + 1) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have opaque_X_property_from_group_data : 2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3)) ≤ (m : ℝ) ^ 2 / 2 := by
    nlinarith
  calc A * (2 + 2 * A * g.η) + A * (m * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))
      = A * (2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))) := by ring
    _ ≤ A * ((m : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_num_ne_zero.le
    _ ≤ A * (A * ((m : ℝ) ^ 4)⁻¹ / 2) := by
        apply mul_le_mul_of_nonneg_left _ h_num_ne_zero.le
        linarith
    _ = A ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by ring

theorem triple_sum_integral_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA commuting_subalgebra_def) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a d μ : ℝ) -
            ((make_tile hT α a α.isLt).truncated_indicator_sum (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), tree_integral_energy hT ℓ α a d ≤ _
  have hm : 0 < 2 * m := by
    have reduction_coordinate_height_dichotomy := hR.m_ge
    have : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) reduction_coordinate_height_dichotomy
    exact Nat.mul_pos (by norm_num) (by exact_mod_cast this)
  have hsplit : ∀ α a, ∑ d ∈ Finset.range (2 * m), tree_integral_energy hT ℓ α a d =
      tree_integral_energy hT ℓ α a 0 + ∑ d ∈ Finset.Ico 1 (2 * m), tree_integral_energy hT ℓ α a d := by
    intro α a
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), tree_integral_energy hT ℓ α a 0 ≤
      (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) := by
    have h_edge_surj := hE.2.2.2.1
    push_cast at h_edge_surj
    calc ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), tree_integral_energy hT ℓ α a 0
        ≤ ∑ α : Fin (2 ^ h), ∑ _a : Fin (2 ^ h), ∫ μ in Set.Ioi (g.beta_times_exponential L),
            (orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => integral_lower_bound_additive_combinatorics_sieve hR hT hE α a
      _ = (2 : ℝ) ^ h * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.beta_times_exponential L),
            (orbit_set_def (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (g.beta_times_exponential L),
            (orbit_set_def (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ) (2 ^ h)
      _ ≤ (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) :=
          mul_le_mul_of_nonneg_left h_edge_surj (by positivity)
  have h1 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), tree_integral_energy hT ℓ α a d ≤
      (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.beta_times_exponential L) + 1) +
        (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) := by
    calc _ ≤ ∑ _α : Fin (2 ^ h), (m * (Real.log ((m : ℝ) * wd / g.beta_times_exponential L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) :=
          Finset.sum_le_sum fun α _ => tree_energy_sum_bound hR hT hE α
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact (add_le_add h0 h1).trans (energy_bound_inequality_additive_combinatorics_sieve hR)

end

end additive_combinatorics_sieve
