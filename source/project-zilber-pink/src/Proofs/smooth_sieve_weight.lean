module
public import Proofs.sieve_parameter_constraints
public import Proofs.bump_function_approximation
public import Proofs.additive_combinatorics_sieve_15
public import Proofs.smoothed_wasserstein_bound
public import Proofs.smoothed_kernel_sum
public import Proofs.bounded_sum_collapse
public import Proofs.clamped_ramp_bounds
public import Proofs.geometric_sum_bounds
public import Proofs.measurable_interval_indicators

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace additive_combinatorics_sieve.smooth_weight_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def twist_action (g : Parameters) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def smooth_weight_function (g : Parameters) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.beta_times_exponential L / 2) (twist_action g L m (m * wd)) (twist_action g L m ((m : ℝ) ^ 2 * wd))

theorem smooth_weight_vanishes_for_nonpositive (g : Parameters) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    smooth_weight_function g L m ℓ wd μ = 0 := by
  simp [smooth_weight_function, weighted_average_with_threshold, not_lt.mpr hμ]

theorem pred_congruence_of_index {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) : w.compatibility_condition_extension_data_boundedness ω S n a q' B e := by
  subst hq
  exact h

theorem uniform_random_variable_preserved_under_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E)
    (e : Γ ≃ Δ) : proper_analytic_action_data fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem pred_reindexing_equiv {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (sign_eq_eval : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n s) {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n s (fun p => q (sign_eq_eval.symm p)) B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P x => s P (sign_eq_eval x)) q B e := by
  intro X hX
  have hX' : proper_analytic_action_data (fun o (p : Fin A × Fin A) => X (sign_eq_eval.symm p) o) :=
    uniform_random_variable_preserved_under_equiv hX (Equiv.piCongrLeft' (fun x => ZMod (q x)) sign_eq_eval)
  have h2 := (h (fun p => X (sign_eq_eval.symm p)) hX').indep_family_reindex hst sign_eq_eval.symm
  have hV : ((fun p => inv_apply_2 (X (sign_eq_eval.symm p))) ∘ sign_eq_eval.symm.symm) = fun x => inv_apply_2 (X x) := by
    funext x
    have key : ∀ y, y = x → inv_apply_2 (X y) = inv_apply_2 (X x) := by rintro y rfl; rfl
    exact key _ (sign_eq_eval.symm_apply_apply x)
  have ha : (fun P => s P ∘ sign_eq_eval.symm.symm) = fun P x => s P (sign_eq_eval x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem log_scale_bounds {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) :
    0 ≤ twist_action g L m (m * wd) ∧ twist_action g L m (m * wd) ≤ twist_action g L m ((m : ℝ) ^ 2 * wd) ∧
      g.beta_times_exponential L / 2 * Real.exp (((twist_action g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have sieve_bound_2 : 0 < g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential Parameters.exponential_eta
    exact mul_pos g.beta_pos_x (Real.exp_pos _)
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hh₀ : 0 < ((m : ℝ) ^ 40)⁻¹ := inv_pos.mpr (by positivity)
  have hh₁ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have house_pow_le_pow_house : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm
  have h_wd_eq : g.beta_times_exponential L ≤ wd := by
    have := hR.h_eta_bound_5
    nlinarith
  have h_nonneg_val_2 : 0 < wd := lt_of_lt_of_le sieve_bound_2 h_wd_eq
  have h_sup_w_pos_2 : wd ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_nonneg_val_2.le hm
  have analytic_at_m : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this h_nonneg_val_2.le
  have hM2 : g.beta_times_exponential L / 2 ≤ (m : ℝ) * wd := by linarith
  have hj2 : 0 < g.beta_times_exponential L / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold twist_action
    refine Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ?_) hh₀.le)
    rw [le_div_iff₀ hj2]
    linarith
  · unfold twist_action
    refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hh₀.le)
    refine Real.log_le_log (div_pos (by linarith) hj2) ?_
    exact div_le_div_of_nonneg_right analytic_at_m hj2.le
  · set x := Real.log ((m : ℝ) ^ 2 * wd / (g.beta_times_exponential L / 2)) with hx
    have ha0 : 0 < (m : ℝ) ^ 2 * wd / (g.beta_times_exponential L / 2) := div_pos (by linarith) hj2
    have hfl : ((twist_action g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) ≤ x / ((m : ℝ) ^ 40)⁻¹ := by
      unfold twist_action
      exact Int.floor_le _
    have hρ : ((ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) < 1 / 20 / ((m : ℝ) ^ 40)⁻¹ + 1 := by
      unfold ceil_eta_over_h
      exact Nat.ceil_lt_add_one (div_nonneg (by norm_num) hh₀.le)
    have hsum : (((twist_action g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) +
        ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹ ≤ x + 1 := by
      have h1 : ((twist_action g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ x := by
        have := mul_le_mul_of_nonneg_right hfl hh₀.le
        rwa [div_mul_cancel₀ _ hh₀.ne'] at this
      have h2 : ((ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          1 / 20 + ((m : ℝ) ^ 40)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hρ.le hh₀.le
        rwa [add_mul, div_mul_cancel₀ _ hh₀.ne', one_mul] at this
      have hh₂ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 2 := by
        have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have : (2 : ℝ) ≤ (m : ℝ) ^ 40 := le_trans exponential_inverse_for_level_two (le_self_pow₀ hm (by norm_num))
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      rw [add_mul]
      linarith
    have exp_nilpotent_intertiner : Real.exp (x + 1) = (m : ℝ) ^ 2 * wd / (g.beta_times_exponential L / 2) * Real.exp 1 := by
      rw [Real.exp_add, hx, Real.exp_log ha0]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc g.beta_times_exponential L / 2 * Real.exp (((twist_action g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
          ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.beta_times_exponential L / 2 * Real.exp (x + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) ^ 2 * wd * Real.exp 1 := by rw [exp_nilpotent_intertiner]; field_simp
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith

theorem smooth_weight_measurable (g : Parameters) (L m : ℕ) (ℓ wd : ℝ) :
    Measurable (smooth_weight_function g L m ℓ wd) :=
  geometric_sum_coefficient_bounds.kernel_measurable _ _ _ _ _ _

theorem bounded_zero_one_smooth_weight_sieve (A α : ℕ) (x : ℝ) : 0 ≤ orbit_set_def A α x ∧ orbit_set_def A α x ≤ 1 := by
  unfold orbit_set_def
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem at_zero_smooth_weight_sieve (A α : ℕ) : orbit_set_def A α 0 = 0 := by
  unfold orbit_set_def
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem continuous_step_function_integral_and_exponential_bounds (A α : ℕ) : Continuous (orbit_set_def A α) := by
  unfold orbit_set_def
  fun_prop

theorem smooth_weight_nonneg (g : Parameters) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ smooth_weight_function g L m ℓ wd μ := by
  have he := property_of_composition (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  unfold smooth_weight_function weighted_average_with_threshold
  split_ifs
  · exact geometric_sum_coefficient_bounds.pair_quantity_nonnegative he (by norm_num) _ _ _
  · exact le_rfl

theorem smooth_weight_composition_satisfies_condition (g : Parameters) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    decreasing_truncated_sequence_prop 1 (zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) α (smooth_weight_function g L m ℓ wd μ)).toNNReal) := by
  refine bounded_measurable_integrable_additive_combinatorics_sieve ?_ ⟨1, fun μ => ?_⟩
  · exact ((continuous_step_function_integral_and_exponential_bounds _ _).measurable.comp (smooth_weight_measurable g L m ℓ wd)).real_toNNReal
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (bounded_zero_one_smooth_weight_sieve _ _ _).1]
    exact (bounded_zero_one_smooth_weight_sieve _ _ _).2

theorem smooth_weight_composition_bounded (g : Parameters) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((zero_or_gamma_selector (fun μ => (orbit_set_def (2 ^ h) α (smooth_weight_function g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold zero_or_gamma_selector
  split_ifs
  · rw [Real.coe_toNNReal _ (bounded_zero_one_smooth_weight_sieve _ _ _).1]
    exact (bounded_zero_one_smooth_weight_sieve _ _ _).2
  · simp

theorem smooth_weight_compact_support (g : Parameters) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, smooth_weight_function g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  have he := property_of_composition (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = g.beta_times_exponential L / 2 := ⟨_, rfl⟩
  have hβ : 0 < β' := by
    rw [hβ']; unfold Parameters.beta_times_exponential Parameters.exponential_eta; have := g.beta_pos_x; positivity
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ, j₁ = twist_action g L m (m * wd) := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℤ, j₂ = twist_action g L m ((m : ℝ) ^ 2 * wd) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  refine ⟨β' * Real.exp (((j₁ : ℝ) - ρ) * h₀), β' * Real.exp (((j₂ : ℝ) + ρ) * h₀),
    by positivity, fun μ hμ => ?_⟩
  unfold smooth_weight_function weighted_average_with_threshold at hμ
  rw [← hh₀, ← hβ', ← hj₁, ← hj₂] at hμ
  split_ifs at hμ with hpos
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (μ / β') / h₀ := ⟨_, rfl⟩
    rw [← hx] at hμ
    have ht : ¬ (⌊x⌋ < j₁ - ρ ∨ j₂ + ρ ≤ ⌊x⌋) := fun hc =>
      hμ (geometric_sum_coefficient_bounds.pair_quantity_vanishes_far_apart he (by norm_num) (by norm_num) hh (by rw [hh₀, ← hρ]; exact hc))
    push Not at ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : (j₁ : ℝ) - ρ ≤ x := by
      have := Int.floor_le x
      have h_coeff_eq_15 : ((j₁ - ρ : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
      push_cast at h_coeff_eq_15
      linarith
    have hx2 : x ≤ (j₂ : ℝ) + ρ := by
      have := Int.lt_floor_add_one x
      have h2' : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ((j₂ + ρ : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h2
      push_cast at h2'
      linarith
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      have nonvanishing_log_representation : x * h₀ = Real.log (μ / β') := by rw [hx]; field_simp
      rw [nonvanishing_log_representation, Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx1 hh.le)) hβ.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx2 hh.le)) hβ.le⟩
  · exact absurd rfl hμ

theorem measurable_nneg_coeq (g : Parameters) (i₀ i₁ i : ℕ) : Measurable (g.interval_indicator_sum i₀ i₁ i) := by
  unfold Parameters.interval_indicator_sum
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (by unfold Parameters.scaled_indicator; exact measurableSet_Ioc)
  · exact measurable_const

theorem g_function_bounded_by_i1 (g : Parameters) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.interval_indicator_sum i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold Parameters.interval_indicator_sum
  split_ifs
  · have hle : ∀ j ∈ Finset.Ico i₀ i₁, (g.scaled_indicator j).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun j _ => by
      unfold Set.indicator
      split_ifs <;> simp
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    have h2 : ((((Finset.Ico i₀ i₁).card • (1 : ℝ≥0)) : ℝ≥0) : ℝ) ≤ i₁ := by
      simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le _ _
    exact (NNReal.coe_le_coe.mpr h1).trans h2
  · simp

theorem g_function_nonzero_implies_i_zero (g : Parameters) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.interval_indicator_sum i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold Parameters.interval_indicator_sum at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    obtain ⟨j, hj, h_j_le_mu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmem := Set.mem_of_indicator_ne_zero h_j_le_mu
    unfold Parameters.scaled_indicator at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hj' := Finset.mem_Ico.mp hj
    have hβ := g.beta_pos_x
    have hη := g.h_eta_pos_3
    constructor
    · have : g.β ≤ g.β * Real.exp (j * g.η) := by
        have : 1 ≤ Real.exp (j * g.η) := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le)
      have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast hj'.2
      nlinarith
  · exact absurd rfl h

theorem cone_integral_inequality_smooth_weight_sieve (p : ℕ) [Fact p.Prime] (g : Parameters) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.defect_log p 1 (zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) α (smooth_weight_function g L m ℓ wd μ)).toNNReal) (g.interval_indicator_sum i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (orbit_set_def (2 ^ h) α (smooth_weight_function g L m ℓ wd μ) - g.interval_indicator_sum i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := smooth_weight_compact_support g L m wd hm hℓ
  have hβ := g.beta_pos_x
  have hst := smooth_weight_composition_satisfies_condition g L m h ℓ wd α
  have key := cone_integral_bound_additive_combinatorics_sieve p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo hβ) hst.1 (fun i => measurable_nneg_coeq g i₀ i₁ i)
    (fun i μ => ⟨(smooth_weight_composition_bounded g L m h ℓ wd α i μ).trans (by have : (0 : ℝ) ≤ i₁ := (by positivity); linarith),
      (g_function_bounded_by_i1 g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.sum_range_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    simp only [zero_or_gamma_selector, ite_true, Real.coe_toNNReal _ (bounded_zero_one_smooth_weight_sieve _ _ _).1]
  · intro i μ kernel_nonzero
    rcases kernel_nonzero with kernel_nonzero | kernel_nonzero
    · unfold zero_or_gamma_selector at kernel_nonzero
      split_ifs at kernel_nonzero with kernel_preservation_bounded_height_polynomials_and_eigenform_existence
      · have hφ : smooth_weight_function g L m ℓ wd μ ≠ 0 := by
          intro h0
          apply kernel_nonzero
          show (orbit_set_def (2 ^ h) α (smooth_weight_function g L m ℓ wd μ)).toNNReal = 0
          rw [h0, at_zero_smooth_weight_sieve]
          simp
        obtain ⟨h1, h2⟩ := hsupp μ hφ
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact absurd rfl kernel_nonzero
    · obtain ⟨_, h1, h2⟩ := g_function_nonzero_implies_i_zero g i₀ i₁ i μ kernel_nonzero
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

end additive_combinatorics_sieve.smooth_weight_sieve
