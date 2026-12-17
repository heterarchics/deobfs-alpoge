module

public import Proofs.approximation_error_bounds_5
public import Proofs.bounded_integral_bounds
public import Proofs.harmonic_sum_bound
public import Proofs.essential_variation_bounds
public import Proofs.piecewise_integral_average_2

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem bounded_variation_approximation_construction {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ β : ℝ} {R : ℕ} (τ : G)
    (hu0 : 1 ≤ u0) (h_ne_zero_right : 0 < Δ) (abs_disc_ge_one : Δ ≤ 1 / 4) (hβ : 0 < β) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (hM1 : 1 ≤ logarithmic_main_term u0 T)
    (h : ℕ → ℝ → ℝ) (c tag_of : ℕ → ℝ) (hc0 : ∀ r : ℕ, 0 ≤ c r)
    (monic_proof : ∀ r : ℕ, Measurable (h r)) (height_bound_with_discriminant_height_and_lattice_definitions : ∀ r u, 0 ≤ h r u ∧ h r u ≤ tag_of r)
    (h_total_degree : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0)
    (h_log_height_eq_2 : ∀ r : ℕ, eVariationOn (h r) Set.univ ≤ ENNReal.ofReal (4 * tag_of r))
    (tag_delta_bound : ∀ r : ℕ, tag_of r * Δ / 8 ≤ ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u)
    (h_integral_bound : ∀ r : ℕ, ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ,
      |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ| ≤
        64 * β / Δ * ∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v)
    (hc : ∀ r : ℕ, r < R → c r * (∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u) =
      ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) :
    Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) ∧ BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ∧
      (∀ u, u ∉ Set.Icc 0 T → ∑ r ∈ Finset.range R, c r * h r u = 0) ∧
      (∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u ∧ ∑ r ∈ Finset.range R, c r * h r u ≤ 16) ∧
      ∫ u in (0 : ℝ)..T, (∑ r ∈ Finset.range R, c r * h r u) ^ 2 ≤ 512 * u0 ∧
      (∀ t, ‖complex_exponential_integral T (fun u => ∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u) t‖ ≤ 128 * (1 / Δ) * logarithmic_main_term u0 T * β) ∧
      (∀ t, t ≠ 0 → ‖complex_exponential_integral T (fun u => ∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u) t‖ ≤ 208 * (1 / Δ) * logarithmic_main_term u0 T / |t|) := by
  have poly_eval_bound : Δ ≤ 1 := by linarith
  have h_pos_u0 : 0 < u0 := by linarith
  have valuation_subring_integral : 0 ≤ T := le_trans (by positivity) hRT
  obtain ⟨htm, product_valuation_bound_relation_valuation_construction, hto, h_tm_bound⟩ := target_function_properties hψ (γ := γ) h_pos_u0 valuation_subring_integral τ
  have h_delta_monotone : ∀ r : ℕ, (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := fun r => by nlinarith
  have add_distrib_rdelta : ∀ r : ℕ, ((r : ℝ) + 1) * Δ = (r : ℝ) * Δ + Δ := fun r => by ring
  have h_target_bound : ∀ u, |target γ ψ u0 T τ u| ≤ 2 := fun u => by
    rw [abs_of_nonneg (product_valuation_bound_relation_valuation_construction u).1]
    have h1 := (product_valuation_bound_relation_valuation_construction u).2
    have h2 : u0 / (u0 + max u 0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_max_right u 0]
    linarith
  have h_is_integral_3 : ∀ a b, IntervalIntegrable (target γ ψ u0 T τ) volume a b :=
    interval_integrable_bounded htm h_target_bound
  have h_log_height_nonneg_3 : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u :=
    fun r => intervalIntegral.integral_nonneg (h_delta_monotone r) (fun u _ => (product_valuation_bound_relation_valuation_construction u).1)
  have h_prod_bound_2 : ∀ r : ℕ, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * (u0 / (u0 + r * Δ)) * Δ := by
    intro r
    calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on (h_delta_monotone r) (h_is_integral_3 _ _) intervalIntegrable_const ?_
          intro u hu
          refine (product_valuation_bound_relation_valuation_construction u).2.trans ?_
          have h0 : (0 : ℝ) ≤ r * Δ := by positivity
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : u0 / (u0 + max u 0) ≤ u0 / (u0 + r * Δ) :=
            div_le_div_of_nonneg_left h_pos_u0.le (by positivity) (by linarith)
          linarith
      _ = 2 * (u0 / (u0 + r * Δ)) * Δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have h_b_lt_one : ∀ r : ℕ, u0 / (u0 + r * Δ) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  have b_pos_x : ∀ r : ℕ, 0 ≤ u0 / (u0 + r * Δ) := fun r => by positivity
  have sum_mem_2 : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * logarithmic_main_term u0 T := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := target γ ψ u0 T τ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => h_is_integral_3 _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
    rw [hsum]
    refine le_trans ?_ h_tm_bound
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hRT
      (Filter.Eventually.of_forall fun u => (product_valuation_bound_relation_valuation_construction u).1) (h_is_integral_3 _ _)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ r : ℕ, r < R → c r * tag_of r ≤ 16 * (u0 / (u0 + r * Δ)) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (tag_delta_bound r) (hc0 r)
    rw [hc r hr] at h1
    have h2 := h_prod_bound_2 r
    have h3 : c r * tag_of r * Δ ≤ 16 * (u0 / (u0 + r * Δ)) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h3 h_ne_zero_right
  have h_psi_prop_2 : ∀ r : ℕ, r < R → c r * tag_of r * Δ ≤
      8 * ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (tag_delta_bound r) (hc0 r)
    rw [hc r hr] at h1
    nlinarith
  have hch : ∀ r : ℕ, r < R → ∀ u, 0 ≤ c r * h r u ∧ c r * h r u ≤ 16 * (u0 / (u0 + r * Δ)) :=
    fun r hr u => ⟨mul_nonneg (hc0 r) (height_bound_with_discriminant_height_and_lattice_definitions r u).1,
      (mul_le_mul_of_nonneg_left (height_bound_with_discriminant_height_and_lattice_definitions r u).2 (hc0 r)).trans (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat r hr)⟩
  have h_nonneg_56 : ∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u := fun u =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc0 r) (height_bound_with_discriminant_height_and_lattice_definitions r u).1
  have h_bound_28 : ∀ u, 0 ≤ u → u < (R : ℝ) * Δ →
      ∃ r, r < R ∧ (r : ℝ) * Δ ≤ u ∧ u < (r : ℝ) * Δ + Δ := by
    intro u hu0 h_u_in_r
    refine ⟨⌊u / Δ⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ h_ne_zero_right).2 h_u_in_r)
    · exact (le_div_iff₀ h_ne_zero_right).1 (Nat.floor_le (by positivity))
    · have := Nat.lt_floor_add_one (u / Δ)
      rw [div_lt_iff₀ h_ne_zero_right] at this
      linarith
  have ratio_bounded : ∀ u, ∑ r ∈ Finset.range R, c r * h r u ≤ 16 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_bound_28 u hu.1 hu.2
      rw [partitioned_sum_collapses_to_one_term h_ne_zero_right hr h c h_total_degree h1 h2]
      linarith [(hch r hr u).2, h_b_lt_one r]
    · rw [partitioned_sum_vanishes_outside_support h_ne_zero_right h c h_total_degree (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have h_field_cond : ∀ u, (R : ℝ) * Δ ≤ u → ∑ r ∈ Finset.range R, c r * h r u = 0 := fun u hu =>
    partitioned_sum_vanishes_outside_support h_ne_zero_right h c h_total_degree (Or.inr hu)
  have h_measurable_5 : Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) :=
    Finset.measurable_sum _ fun r _ => measurable_const.mul (monic_proof r)
  have h_eval_abs_ge_one : ∀ u, |∑ r ∈ Finset.range R, c r * h r u| ≤ 16 := fun u => by
    rw [abs_of_nonneg (h_nonneg_56 u)]
    exact ratio_bounded u
  have piecewise_integral_bound : ∀ u, |piecewise_integral_average γ ψ u0 T Δ R τ u| ≤ 2 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_bound_28 u hu.1 hu.2
      rw [piecewise_integral_average_on_subinterval h_ne_zero_right hr τ h1 (by rw [add_distrib_rdelta]; exact h2)]
      rw [abs_of_nonneg (div_nonneg (h_log_height_nonneg_3 r) h_ne_zero_right.le), div_le_iff₀ h_ne_zero_right]
      nlinarith [h_prod_bound_2 r, h_b_lt_one r]
    · rw [piecewise_integral_average_vanishes_outside_support h_ne_zero_right τ (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have local_smoothness : Measurable (piecewise_integral_average γ ψ u0 T Δ R τ) := by
    unfold piecewise_integral_average
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)
  have h_f : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (64 * (1 / Δ) * logarithmic_main_term u0 T) := by
    refine (eVariationOn_finset_sum_le _ _ _).trans ?_
    calc ∑ r ∈ Finset.range R, eVariationOn (fun u => c r * h r u) (Set.Icc 0 T)
        ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (32 / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          refine Finset.sum_le_sum fun r hrR => ?_
          refine (eVariationOn_smul_le_x _ _ _).trans ?_
          refine le_trans (b := ENNReal.ofReal |c r| * ENNReal.ofReal (4 * tag_of r)) (by
            gcongr
            exact (eVariationOn.mono _ (Set.subset_univ _)).trans (h_log_height_eq_2 r)) ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hc0 r)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ h_ne_zero_right]
          nlinarith [h_psi_prop_2 r (Finset.mem_range.1 hrR)]
      _ = ENNReal.ofReal (32 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity) (h_log_height_nonneg_3 r)),
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal (64 * (1 / Δ) * logarithmic_main_term u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 32 / Δ * (2 * logarithmic_main_term u0 T) ≤ 64 * (1 / Δ) * logarithmic_main_term u0 T :=
            le_of_eq (by ring)
          exact le_trans (mul_le_mul_of_nonneg_left sum_mem_2 (by positivity)) this
  have h_span_eq_germ_submodule : eVariationOn (piecewise_integral_average γ ψ u0 T Δ R τ) (Set.Icc 0 T) ≤
      ENNReal.ofReal (4 * (1 / Δ) * logarithmic_main_term u0 T) := by
    unfold piecewise_integral_average
    refine (eVariationOn_finset_sum_le _ _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 *
            ((∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) / Δ)) :=
          Finset.sum_le_sum fun r _ => eVariationOn_indicator_bound (div_nonneg (h_log_height_nonneg_3 r) h_ne_zero_right.le) (h_delta_monotone r)
      _ = ENNReal.ofReal (2 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by norm_num)
            (div_nonneg (h_log_height_nonneg_3 r) h_ne_zero_right.le)), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ ≤ ENNReal.ofReal (4 * (1 / Δ) * logarithmic_main_term u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 / Δ * (2 * logarithmic_main_term u0 T) = 4 * (1 / Δ) * logarithmic_main_term u0 T := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left sum_mem_2 (by positivity)
  have bounded_variation_sum : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_f
  refine ⟨h_measurable_5, bounded_variation_sum, ?_, fun u => ⟨h_nonneg_56 u, ratio_bounded u⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact partitioned_sum_vanishes_outside_support h_ne_zero_right h c h_total_degree (Or.inl hu)
    · exact h_field_cond u (by linarith)
  ·
    have hsq : ∀ a b, IntervalIntegrable (fun u => (∑ r ∈ Finset.range R, c r * h r u) ^ 2) volume a b :=
      interval_integrable_bounded (h_measurable_5.pow_const 2) (K := 256) fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [h_nonneg_56 u, ratio_bounded u]
    rw [integral_split_over_subintervals h_ne_zero_right hRT hsq (fun u hu _ => by rw [h_field_cond u hu]; norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          (∑ r ∈ Finset.range R, c r * h r u) ^ 2
        ≤ ∑ r ∈ Finset.range R, 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [integral_eqOn_replace (h_delta_monotone r) (g' := fun u => (c r * h r u) ^ 2) (fun u hu => by
            simp only
            rw [partitioned_sum_collapses_to_one_term h_ne_zero_right (Finset.mem_range.1 hr) h c h_total_degree hu.1.le (by rw [← add_distrib_rdelta]; exact hu.2)])]
          calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (16 * (u0 / (u0 + r * Δ))) ^ 2 := by
                refine intervalIntegral.integral_mono_on (h_delta_monotone r) ?_ intervalIntegrable_const ?_
                · exact interval_integrable_bounded ((measurable_const.mul (monic_proof r)).pow_const 2)
                    (K := (16 * (u0 / (u0 + r * Δ))) ^ 2) (fun u => by
                      rw [abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                        (hch r (Finset.mem_range.1 hr) u).2 2) _ _
                · intro u _
                  exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                    (hch r (Finset.mem_range.1 hr) u).2 2
            _ = 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
      _ = 256 * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (Δ + u0) := by
          gcongr
          exact squared_harmonic_sum_bound h_pos_u0 h_ne_zero_right R
      _ ≤ 512 * u0 := by linarith
  ·
    intro t
    have h_interval_integrable : ∀ a b, IntervalIntegrable (fun u => ∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u) volume a b :=
      interval_integrable_bounded (h_measurable_5.sub local_smoothness) (K := 18) fun u => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (piecewise_integral_average γ ψ u0 T Δ R τ u)
        linarith [h_eval_abs_ge_one u, piecewise_integral_bound u]
    refine (truncated_integral_bound_bump_function_integral_bounds valuation_subring_integral (h_interval_integrable 0 T) t).trans ?_
    have interval_integrable_sum : ∀ a b, IntervalIntegrable (fun u => |∑ r ∈ Finset.range R, c r * h r u -
        piecewise_integral_average γ ψ u0 T Δ R τ u|) volume a b := fun a b => (h_interval_integrable a b).abs
    rw [integral_split_over_subintervals h_ne_zero_right hRT interval_integrable_sum (fun u hu _ => by
      rw [h_field_cond u hu, piecewise_integral_average_vanishes_outside_support h_ne_zero_right τ (Or.inr hu)]
      norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          |∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u|
        ≤ ∑ r ∈ Finset.range R, 64 * β / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          rw [integral_eqOn_replace (h_delta_monotone r) (g' := fun u => c r *
              |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ|) (fun u hu => by
            simp only
            rw [partitioned_sum_collapses_to_one_term h_ne_zero_right hr' h c h_total_degree hu.1.le (by rw [← add_distrib_rdelta]; exact hu.2),
              piecewise_integral_average_on_subinterval h_ne_zero_right hr' τ hu.1.le hu.2, ← hc r hr', ← abs_of_nonneg (hc0 r), ← abs_mul,
              abs_of_nonneg (hc0 r)]
            congr 1
            ring)]
          rw [intervalIntegral.integral_const_mul, ← hc r hr', add_distrib_rdelta]
          have := mul_le_mul_of_nonneg_left (h_integral_bound r) (hc0 r)
          linarith
      _ = 64 * β / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * β / Δ * (2 * logarithmic_main_term u0 T) := by gcongr
      _ = 128 * (1 / Δ) * logarithmic_main_term u0 T * β := by ring
  ·
    intro t ht
    have h_e_variation_bound : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u) (Set.Icc 0 T) ≤ ENNReal.ofReal (68 * (1 / Δ) * logarithmic_main_term u0 T) := by
      refine (eVariationOn_sub_le _ _ _).trans ?_
      refine (add_le_add h_f h_span_eq_germ_submodule).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have hbv : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_e_variation_bound
    have obtain_last : ∀ u ∈ Set.Icc 0 T, |∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u| ≤ 18 :=
      fun u _ => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (piecewise_integral_average γ ψ u0 T Δ R τ u)
        linarith [h_eval_abs_ge_one u, piecewise_integral_bound u]
    refine (truncated_integral_bound_by_variation valuation_subring_integral (h_measurable_5.sub local_smoothness) hbv obtain_last ht).trans ?_
    have coord_i_le_k_sq : (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal ≤ 68 * (1 / Δ) * logarithmic_main_term u0 T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h_e_variation_bound
    have hmM : 1 ≤ (1 / Δ) * logarithmic_main_term u0 T := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ h_ne_zero_right]; linarith
      nlinarith
    rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
    have e1 : 208 * (1 / Δ) * logarithmic_main_term u0 T = 208 * ((1 / Δ) * logarithmic_main_term u0 T) := by ring
    have e2 : 68 * (1 / Δ) * logarithmic_main_term u0 T = 68 * ((1 / Δ) * logarithmic_main_term u0 T) := by ring
    rw [e1]
    rw [e2] at coord_i_le_k_sq
    show 2 * (2 * 18 + (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - piecewise_integral_average γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal) ≤ 208 * ((1 / Δ) * logarithmic_main_term u0 T)
    linarith

end spectral_character_approximation.bump_function_integral_bounds
