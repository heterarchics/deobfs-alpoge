module

public import Proofs.interval_endpoint_defs

@[expose] public section

open scoped BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

theorem geometric_log_sum_bounds_growth_sequence_moments_2 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

def slope_to_one_point (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def fiber_card (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / probabilistic_independence_bounds.eval_option_pl_u η⌋₊
def sequence_term (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * slope_to_one_point η ^ k / (1 - η / 4)
def sequence_finset (θ η L : ℝ) : Finset ℝ := (Finset.range (fiber_card θ η)).image (sequence_term θ η L)

variable {θ η L : ℝ}

theorem growth_factor_and_f_bounds (hη : 0 < η) (eta_bound : η < 1 / 4) : 1 < slope_to_one_point η ∧ slope_to_one_point η ≤ 1 + η ∧ η / 2 ≤ probabilistic_independence_bounds.eval_option_pl_u η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem lower_endpoint_of_sequence_term (eta_bound : η < 1 / 4) (k : ℕ) : probabilistic_independence_bounds.lo η (sequence_term θ η L k) = θ * L * slope_to_one_point η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem upper_endpoint_of_sequence_term (k : ℕ) : probabilistic_independence_bounds.hi_embedding η (sequence_term θ η L k) = θ * L * slope_to_one_point η ^ (k + 1) := by
  rw [probabilistic_independence_bounds.hi_embedding, sequence_term, pow_succ, ← mul_assoc, slope_to_one_point]
  ring

theorem sequence_term_strict_mono (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (eta_bound : η < 1 / 4) (hL : 0 < L) :
    StrictMono (sequence_term θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (growth_factor_and_f_bounds hη eta_bound).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem iteration_count_bounds (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_bound : η < 1 / 4) :
    θ * slope_to_one_point η ^ fiber_card θ η ≤ 1 ∧ 1 - η ≤ θ * slope_to_one_point η ^ fiber_card θ η ∧ (fiber_card θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := growth_factor_and_f_bounds hη eta_bound
  have hθ : 0 < θ := by linarith
  have hw : 0 < probabilistic_independence_bounds.eval_option_pl_u η := by linarith
  have log_nonneg_4 : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have log_inv_le_one : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (fiber_card θ η : ℝ) ≤ Real.log θ⁻¹ / probabilistic_independence_bounds.eval_option_pl_u η := Nat.floor_le (div_nonneg log_nonneg_4 hw.le)
  have above : Real.log θ⁻¹ / probabilistic_independence_bounds.eval_option_pl_u η < (fiber_card θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (slope_to_one_point η ^ k) = k * probabilistic_independence_bounds.eval_option_pl_u η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * slope_to_one_point η ^ fiber_card θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * slope_to_one_point η ^ fiber_card θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (fiber_card θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_bound : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη eta_bound hL

theorem finset_element_bounds : ∀ l ∈ sequence_finset θ η L, L / 2 ≤ l ∧ probabilistic_independence_bounds.hi_embedding η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (growth_factor_and_f_bounds hη eta_bound).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [sequence_term, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [upper_endpoint_of_sequence_term]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (iteration_count_bounds h0 h1 hη eta_bound).1 hL.le]

omit h1 in
theorem set_elements_strictly_increasing : ∀ l ∈ sequence_finset θ η L, ∀ l' ∈ sequence_finset θ η L, l < l' → probabilistic_independence_bounds.hi_embedding η l ≤ probabilistic_independence_bounds.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [upper_endpoint_of_sequence_term, lower_endpoint_of_sequence_term eta_bound]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (growth_factor_and_f_bounds hη eta_bound).1.le
    ((sequence_term_strict_mono h0 hη eta_bound hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem set_cardinality_bound : ((sequence_finset θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (iteration_count_bounds h0 h1 hη eta_bound).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem sum_reindex_as_geometric (f : ℝ → ℝ) :
    ∑ l ∈ sequence_finset θ η L, f (probabilistic_independence_bounds.lo η l) = ∑ k ∈ Finset.range (fiber_card θ η), f (θ * L * slope_to_one_point η ^ k) := by
  rw [sequence_finset, Finset.sum_image (sequence_term_strict_mono h0 hη eta_bound hL).injective.injOn]
  simp only [lower_endpoint_of_sequence_term eta_bound]

theorem first_moment_approximation : |∑ l ∈ sequence_finset θ η L, probabilistic_independence_bounds.lo η l * probabilistic_independence_bounds.eval_option_pl_u η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := growth_factor_and_f_bounds hη eta_bound
  obtain ⟨c₁, c₂, -⟩ := iteration_count_bounds h0 h1 hη eta_bound
  obtain ⟨s₁, s₂⟩ := geometric_log_sum_bounds_growth_sequence_moments_2 (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (fiber_card θ η)
  rw [sum_reindex_as_geometric h0 hη eta_bound hL (· * probabilistic_independence_bounds.eval_option_pl_u η)]
  change |∑ k ∈ _, _ * Real.log (slope_to_one_point η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (fiber_card θ η), θ * L * slope_to_one_point η ^ k * Real.log (slope_to_one_point η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have h_dvd_trans : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem second_moment_approximation :
    |∑ l ∈ sequence_finset θ η L, probabilistic_independence_bounds.lo η l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := growth_factor_and_f_bounds hη eta_bound
  obtain ⟨c₁, c₂, -⟩ := iteration_count_bounds h0 h1 hη eta_bound
  obtain ⟨s₁, s₂⟩ := geometric_log_sum_bounds_growth_sequence_moments_2 (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (fiber_card θ η)
  rw [sum_reindex_as_geometric h0 hη eta_bound hL (· ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η)]
  set S := ∑ k ∈ Finset.range (fiber_card θ η), (θ * L * slope_to_one_point η ^ k) ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η
  have LT_no_boundary_negative_pair : ∑ k ∈ Finset.range (fiber_card θ η), (θ * L) ^ 2 * (slope_to_one_point η ^ 2) ^ k * Real.log (slope_to_one_point η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (slope_to_one_point η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (slope_to_one_point η ^ 2) ^ fiber_card θ η = (θ * slope_to_one_point η ^ fiber_card θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [LT_no_boundary_negative_pair, last] at s₁ s₂
  set u := θ * slope_to_one_point η ^ fiber_card θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : slope_to_one_point η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h_dvd_trans : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have eta_l_sq_nonneg : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
