module

public import Proofs.interval_indicator_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators
noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
open _root_.entropy_decomposition_determinant

theorem geometric_log_sum_bounds_growth_sequence_moments_3 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have hl : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hu : ρ - 1 ≤ ρ * Real.log ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le, mul_inv_cancel₀ hρ.ne']
  induction K with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a * ρ ^ n := mul_nonneg ha (pow_nonneg hρ.le n)
    simp only [Finset.sum_range_succ, show a * ρ ^ (n + 1) = a * ρ ^ n * ρ by ring]
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left hl hp], by linarith [ih.2, mul_le_mul_of_nonneg_left hu hp]⟩

def growth_factor_growth_sequence_moments (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def floor_log_theta_inverse_over_f (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / probabilistic_independence_bounds.log_ratio_expr η⌋₊
def sequence_term (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * growth_factor_growth_sequence_moments η ^ k / (1 - η / 4)
def sequence_finset (θ η L : ℝ) : Finset ℝ := (Finset.range (floor_log_theta_inverse_over_f θ η)).image (sequence_term θ η L)

variable {θ η L : ℝ}

theorem eta_function_bounds_growth_sequence_moments (hη : 0 < η) (eta_bound : η < 1 / 4) : 1 < growth_factor_growth_sequence_moments η ∧ growth_factor_growth_sequence_moments η ≤ 1 + η ∧ η / 2 ≤ probabilistic_independence_bounds.log_ratio_expr η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < growth_factor_growth_sequence_moments η := by rw [growth_factor_growth_sequence_moments, lt_div_iff₀ hd]; linarith
  have r₃ : (growth_factor_growth_sequence_moments η)⁻¹ ≤ 1 - η / 2 := by rw [growth_factor_growth_sequence_moments, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [growth_factor_growth_sequence_moments, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (growth_factor_growth_sequence_moments η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < growth_factor_growth_sequence_moments η))⟩

theorem lo_of_step_equals_theta_L_times_power (eta_bound : η < 1 / 4) (k : ℕ) : probabilistic_independence_bounds.lo η (sequence_term θ η L k) = θ * L * growth_factor_growth_sequence_moments η ^ k := by
  unfold probabilistic_independence_bounds.lo sequence_term; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem of_step_equals_theta_L_times_power (k : ℕ) : probabilistic_independence_bounds.hi_expand η (sequence_term θ η L k) = θ * L * growth_factor_growth_sequence_moments η ^ (k + 1) := by
  rw [probabilistic_independence_bounds.hi_expand, sequence_term, pow_succ]
  generalize growth_factor_growth_sequence_moments η ^ k = p; rw [growth_factor_growth_sequence_moments]; ring

theorem step_function_strictly_monotone (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (eta_bound : η < 1 / 4) (hL : 0 < L) :
    StrictMono (sequence_term θ η L) := by
  intro a b hab
  unfold sequence_term
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (eta_function_bounds_growth_sequence_moments hη eta_bound).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem critical_power_bounds (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_bound : η < 1 / 4) :
    θ * growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η ≤ 1 ∧ 1 - η ≤ θ * growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η ∧ (floor_log_theta_inverse_over_f θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := eta_function_bounds_growth_sequence_moments hη eta_bound
  have hθ : 0 < θ := by linarith
  have hρ : 0 < growth_factor_growth_sequence_moments η := by linarith
  have wpos : 0 < probabilistic_independence_bounds.log_ratio_expr η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (floor_log_theta_inverse_over_f θ η : ℝ) * probabilistic_independence_bounds.log_ratio_expr η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have triple_y_one_one_y_inv : Real.log θ⁻¹ < ((floor_log_theta_inverse_over_f θ η : ℝ) + 1) * probabilistic_independence_bounds.log_ratio_expr η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have theta_log_map : ∀ k : ℕ, Real.log (θ * growth_factor_growth_sequence_moments η ^ k) = Real.log θ + k * probabilistic_independence_bounds.log_ratio_expr η := fun k => by rw [show probabilistic_independence_bounds.log_ratio_expr η = Real.log (growth_factor_growth_sequence_moments η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η) ≤ 0 by rw [theta_log_map]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * growth_factor_growth_sequence_moments η ^ (floor_log_theta_inverse_over_f θ η + 1)) := by rw [theta_log_map]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (floor_log_theta_inverse_over_f θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_bound : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη eta_bound hL

theorem elements_of_set_bounded : ∀ l ∈ sequence_finset θ η L, L / 2 ≤ l ∧ probabilistic_independence_bounds.hi_expand η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := eta_function_bounds_growth_sequence_moments hη eta_bound
  have coeff_mul_hull : 0 < θ * L := mul_pos (by linarith) hL
  have mono : growth_factor_growth_sequence_moments η ^ (k + 1) ≤ growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [sequence_term, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right coeff_mul_hull.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [of_step_equals_theta_L_times_power]
    nlinarith [mul_le_mul_of_nonneg_left mono coeff_mul_hull.le, mul_le_mul_of_nonneg_left (critical_power_bounds h0 h1 hη eta_bound).1 hL.le]

omit h1 in
theorem consecutive_elements_gap : ∀ l ∈ sequence_finset θ η L, ∀ l' ∈ sequence_finset θ η L, l < l' → probabilistic_independence_bounds.hi_expand η l ≤ probabilistic_independence_bounds.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : growth_factor_growth_sequence_moments η ^ (k + 1) ≤ growth_factor_growth_sequence_moments η ^ k' :=
    pow_le_pow_right₀ (eta_function_bounds_growth_sequence_moments hη eta_bound).1.le ((step_function_strictly_monotone h0 hη eta_bound hL).lt_iff_lt.1 hlt)
  rw [of_step_equals_theta_L_times_power, lo_of_step_equals_theta_L_times_power eta_bound]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem cardinality_bound_two_over_eta : ((sequence_finset θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (sequence_finset θ η L).card ≤ floor_log_theta_inverse_over_f θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (critical_power_bounds h0 h1 hη eta_bound).2.2

omit h1 in
theorem sum_reindex_geometric (f : ℝ → ℝ) :
    ∑ l ∈ sequence_finset θ η L, f (probabilistic_independence_bounds.lo η l) = ∑ k ∈ Finset.range (floor_log_theta_inverse_over_f θ η), f (θ * L * growth_factor_growth_sequence_moments η ^ k) := by
  unfold sequence_finset
  rw [Finset.sum_image (Set.injOn_of_injective (step_function_strictly_monotone h0 hη eta_bound hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [lo_of_step_equals_theta_L_times_power eta_bound]

theorem first_moment_approximation_bound : |∑ l ∈ sequence_finset θ η L, probabilistic_independence_bounds.lo η l * probabilistic_independence_bounds.log_ratio_expr η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := eta_function_bounds_growth_sequence_moments hη eta_bound
  obtain ⟨u₁, sum_problem_instance_parameters, -⟩ := critical_power_bounds h0 h1 hη eta_bound
  have coeff_mul_hull : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [sum_reindex_geometric h0 hη eta_bound hL (· * probabilistic_independence_bounds.log_ratio_expr η)]
  change |∑ k ∈ Finset.range (floor_log_theta_inverse_over_f θ η), θ * L * growth_factor_growth_sequence_moments η ^ k * Real.log (growth_factor_growth_sequence_moments η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := geometric_log_sum_bounds_growth_sequence_moments_3 coeff_mul_hull (by linarith : 0 < growth_factor_growth_sequence_moments η) (floor_log_theta_inverse_over_f θ η)
  set S := ∑ k ∈ Finset.range (floor_log_theta_inverse_over_f θ η), θ * L * growth_factor_growth_sequence_moments η ^ k * Real.log (growth_factor_growth_sequence_moments η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg coeff_mul_hull (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right sum_problem_instance_parameters hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem second_moment_approximation_bound :
    |∑ l ∈ sequence_finset θ η L, probabilistic_independence_bounds.lo η l ^ 2 * probabilistic_independence_bounds.log_ratio_expr η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := eta_function_bounds_growth_sequence_moments hη eta_bound
  obtain ⟨u₁, sum_problem_instance_parameters, -⟩ := critical_power_bounds h0 h1 hη eta_bound
  rw [sum_reindex_geometric h0 hη eta_bound hL (· ^ 2 * probabilistic_independence_bounds.log_ratio_expr η)]
  obtain ⟨g₁, g₂⟩ := geometric_log_sum_bounds_growth_sequence_moments_3 (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < growth_factor_growth_sequence_moments η) 2) (floor_log_theta_inverse_over_f θ η)
  have two : ∑ k ∈ Finset.range (floor_log_theta_inverse_over_f θ η), (θ * L) ^ 2 * (growth_factor_growth_sequence_moments η ^ 2) ^ k * Real.log (growth_factor_growth_sequence_moments η ^ 2) =
      2 * ∑ k ∈ Finset.range (floor_log_theta_inverse_over_f θ η), (θ * L * growth_factor_growth_sequence_moments η ^ k) ^ 2 * probabilistic_independence_bounds.log_ratio_expr η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show probabilistic_independence_bounds.log_ratio_expr η = Real.log (growth_factor_growth_sequence_moments η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (growth_factor_growth_sequence_moments η ^ 2) ^ floor_log_theta_inverse_over_f θ η = (θ * growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (floor_log_theta_inverse_over_f θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (floor_log_theta_inverse_over_f θ η), (θ * L * growth_factor_growth_sequence_moments η ^ k) ^ 2 * probabilistic_independence_bounds.log_ratio_expr η
  set u := θ * growth_factor_growth_sequence_moments η ^ floor_log_theta_inverse_over_f θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) sum_problem_instance_parameters]
  have q₃ : growth_factor_growth_sequence_moments η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ growth_factor_growth_sequence_moments η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
