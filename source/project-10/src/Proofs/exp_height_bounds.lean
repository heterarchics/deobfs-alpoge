module
public import Proofs.auxiliary_data_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence

def ceil_exp_witt_coefficient_bounds (H : ℝ) : ℕ := ⌈Real.exp H⌉₊

def floor_exp_div_plus_one (H : ℝ) (W : ℕ) : ℕ := ⌊Real.exp (H / W)⌋₊ + 1

theorem log_nonpos_implies_le_one {y : ℝ} (hy : 0 < y) (h : Real.log y ≤ 0) : y ≤ 1 := by
  rw [← Real.exp_log hy]; exact Real.exp_le_one_iff.mpr h

theorem exp_t_plus_one_le_exp_t_plus_one_witt_coefficient_bounds {t : ℝ} (ht : 0 ≤ t) : Real.exp t + 1 ≤ Real.exp (t + 1) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]; nlinarith

theorem ceil_exp_properties {H : ℝ} (hH : 0 ≤ H) :
    1 ≤ ceil_exp_witt_coefficient_bounds H ∧ Real.exp H ≤ ceil_exp_witt_coefficient_bounds H ∧ Real.log (ceil_exp_witt_coefficient_bounds H) ≤ H + 1 := by
  have h1 : 1 ≤ Real.exp H := Real.one_le_exp hH
  have hle : Real.exp H ≤ ceil_exp_witt_coefficient_bounds H := Nat.le_ceil _
  have hlt : (ceil_exp_witt_coefficient_bounds H : ℝ) < Real.exp H + 1 := Nat.ceil_lt_add_one (Real.exp_pos H).le
  have hpos : (0 : ℝ) < ceil_exp_witt_coefficient_bounds H := by linarith
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ ceil_exp_witt_coefficient_bounds H), hle, ?_⟩
  rw [Real.log_le_iff_le_exp hpos]
  linarith [exp_t_plus_one_le_exp_t_plus_one_witt_coefficient_bounds hH]

theorem floor_exp_div_plus_one_properties {H : ℝ} {W : ℕ} (hH : 0 ≤ H) (hW : 0 < W) :
    2 ≤ floor_exp_div_plus_one H W ∧ H / W < Real.log (floor_exp_div_plus_one H W) ∧ Real.log (floor_exp_div_plus_one H W) ≤ H / W + 1 := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have ht : 0 ≤ H / W := div_nonneg hH hW'.le
  have h1 : 1 ≤ Real.exp (H / W) := Real.one_le_exp ht
  have hfl : 1 ≤ ⌊Real.exp (H / W)⌋₊ := Nat.le_floor (by simpa using h1)
  have hlt : Real.exp (H / W) < floor_exp_div_plus_one H W := by
    unfold floor_exp_div_plus_one; push_cast; exact Nat.lt_floor_add_one _
  have hle : (floor_exp_div_plus_one H W : ℝ) ≤ Real.exp (H / W) + 1 := by
    unfold floor_exp_div_plus_one; push_cast; linarith [Nat.floor_le (Real.exp_pos (H / W)).le]
  have hpos : (0 : ℝ) < floor_exp_div_plus_one H W := by linarith
  refine ⟨by unfold floor_exp_div_plus_one; omega, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt hpos]; exact hlt
  · rw [Real.log_le_iff_le_exp hpos]; linarith [exp_t_plus_one_le_exp_t_plus_one_witt_coefficient_bounds ht]

theorem log_height_inverse_nat {N : ℕ} (hN : 1 ≤ N) :
    Height.logHeight₁ ((N : ℚ)⁻¹) = Real.log N := by
  rw [Height.logHeight₁_inv, Rat.logHeight₁_eq_log_max]
  simp [max_eq_left hN]

theorem norm_embedding_inverse_nat {L : Type} [Field L] (τ : L →+* ℂ) (N : ℕ) :
    ‖τ (((N : ℚ)⁻¹ : ℚ) : L)‖ = (N : ℝ)⁻¹ := by
  rw [map_ratCast]; simp

theorem unit_norm_bounds {L : Type} [Field L] (τ : L →+* ℂ) {H : ℝ} {x y : L} (hxy : x * y = 1)
    (hx : ‖τ x‖ ≤ Real.exp H) (hy : ‖τ y‖ ≤ Real.exp H) :
    0 < ‖τ x‖ ∧ ‖τ y‖ = ‖τ x‖⁻¹ ∧ Real.log ‖τ x‖ ≤ H ∧ -Real.log ‖τ x‖ ≤ H := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hpos : 0 < ‖τ x‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hx0)
  have H_product_rule : ‖τ x‖ * ‖τ y‖ = 1 := by rw [← norm_mul, ← map_mul, hxy, map_one, norm_one]
  have hinv : ‖τ y‖ = ‖τ x‖⁻¹ := eq_inv_of_mul_eq_one_right H_product_rule
  refine ⟨hpos, hinv, (Real.log_le_iff_le_exp hpos).mpr hx, ?_⟩
  rw [← Real.log_inv, ← hinv]
  exact (Real.log_le_iff_le_exp (by rw [hinv]; positivity)).mpr hy

theorem integer_to_auxiliary_approximation_implication : implies_approximation_to_auxiliary := by
  intro hR Φ s W D₀ l L _ _ x inv ξ φ τ H hW hH hx
  obtain ⟨hN1, prod_le_exp_sum, h_n_exists_2⟩ := ceil_exp_properties hH
  obtain ⟨hM2, m_plus_one_le_exp, place_log_norm_bound⟩ := floor_exp_div_plus_one_properties hH hW
  have h_pos_n : (0 : ℝ) < ceil_exp_witt_coefficient_bounds H := by exact_mod_cast (by omega : 0 < ceil_exp_witt_coefficient_bounds H)
  have m_pos_x : (0 : ℝ) < floor_exp_div_plus_one H W := by exact_mod_cast (by omega : 0 < floor_exp_div_plus_one H W)
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have is_homogeneous_2 : H < W * Real.log (floor_exp_div_plus_one H W) := by
    have := (div_lt_iff₀ hWr).mp m_plus_one_le_exp; linarith
  have le_of_kernel : H / W ≤ H := div_le_self hH (by exact_mod_cast hW)
  have hb := fun a => unit_norm_bounds τ (hx a).1 (hx a).2 (hx (inv a)).2
  choose e he using fun i => hR (-Real.log ‖τ (x (ξ i))‖) (Real.log (floor_exp_div_plus_one H W)) H W hW
    (abs_le.mpr ⟨by linarith [(hb (ξ i)).2.2.1], by linarith [(hb (ξ i)).2.2.2]⟩) is_homogeneous_2
  have key : ∀ (k : ℤ) (z : L), ‖τ ((((floor_exp_div_plus_one H W : ℚ)⁻¹ : ℚ) : L) ^ k * z)‖ =
      ((floor_exp_div_plus_one H W : ℝ)⁻¹) ^ k * ‖τ z‖ := by
    intro k z; rw [map_mul, map_zpow₀, norm_mul, norm_zpow, norm_embedding_inverse_nat]
  have h_integral_bound_2 : ∀ (k : ℤ) (t : ℝ), 0 < t →
      Real.log (((floor_exp_div_plus_one H W : ℝ)⁻¹) ^ k * t) = -(k * Real.log (floor_exp_div_plus_one H W)) + Real.log t := by
    intro k t ht
    rw [Real.log_mul (by positivity) ht.ne', Real.log_zpow, Real.log_inv]; ring
  refine ⟨(floor_exp_div_plus_one H W : ℚ)⁻¹, (ceil_exp_witt_coefficient_bounds H : ℚ)⁻¹, e, by positivity, by positivity, ?_, ?_,
    fun i => (he i).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [log_height_inverse_nat (by omega)]; linarith
  · rw [log_height_inverse_nat hN1]; linarith
  · intro a
    rw [map_mul, norm_mul, norm_embedding_inverse_nat, inv_mul_le_iff₀ h_pos_n, mul_one]
    exact (hx a).2.trans prod_le_exp_sum
  · rw [norm_embedding_inverse_nat]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
  · rw [norm_embedding_inverse_nat]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ floor_exp_div_plus_one H W))
  · intro i
    obtain ⟨hpos, hinv, -, -⟩ := hb (ξ i)
    obtain ⟨-, h1, h2⟩ := he i
    constructor
    · rw [key]
      apply log_nonpos_implies_le_one (by rw [hinv]; positivity)
      rw [h_integral_bound_2 _ _ (by rw [hinv]; positivity), hinv, Real.log_inv]
      push_cast; linarith
    · rw [mul_comm, key]
      apply log_nonpos_implies_le_one (by positivity)
      rw [h_integral_bound_2 _ _ hpos]
      push_cast; linarith
  · obtain ⟨hpos, -, -, -⟩ := hb φ
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, norm_div, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_embedding_inverse_nat, norm_embedding_inverse_nat,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
    have h1 : (D₀ : ℝ) * Real.log (ceil_exp_witt_coefficient_bounds H) ≤ D₀ * (H + 1) :=
      mul_le_mul_of_nonneg_left h_n_exists_2 (Nat.cast_nonneg _)
    have h2 : (W : ℝ) * Real.log (floor_exp_div_plus_one H W) ≤ H + W := by
      have := mul_le_mul_of_nonneg_left place_log_norm_bound hWr.le
      rwa [mul_add, mul_div_cancel₀ _ hWr.ne', mul_one] at this
    linarith

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
