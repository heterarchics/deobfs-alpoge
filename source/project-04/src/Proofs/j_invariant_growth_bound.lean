module
public import Proofs.discriminant_norm_bounds
public import Proofs.eisenstein_series_bound

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma fundamental_domain_im_lower_bound {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  nlinarith

private lemma exp_100_lower_bound : (108000 : ℝ) ≤ Real.exp 100 := by
  have h_pos_anti : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have bounded_rational_projection_with_lifting_main_implication_chains : Real.exp 100 = Real.exp 25 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [bounded_rational_projection_with_lifting_main_implication_chains]
  calc (108000 : ℝ) ≤ 26 ^ 4 := by norm_num
    _ ≤ Real.exp 25 ^ 4 := pow_le_pow_left₀ (by norm_num) h_pos_anti 4

private lemma norm_equals_e4_cubed_over_discriminant (τ : ℍ) :
    ‖modular_j_invariant_ratio τ‖ = ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
  rw [modular_j_invariant_ratio, norm_div, norm_pow]

private lemma norm_upper_bound_fundamental_domain (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖modular_j_invariant_ratio τ‖ ≤ Real.exp (2 * π * τ.im + 100) := by
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := discriminant_norm_lower_bound_valuation_height_bounds_5_2 τ hτ
  rw [hinv] at hD
  have hE := e4_norm_bound_large_im τ hτ
  have lie_adj_intertwining : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
  have hpos : 0 < e⁻¹ / 4 := by positivity
  rw [norm_equals_e4_cubed_over_discriminant, Real.exp_add, ← he]
  calc ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (e⁻¹ / 4) :=
        div_le_div_of_nonneg_left (by positivity) hpos hD
    _ ≤ 30 ^ 3 / (e⁻¹ / 4) := div_le_div_of_nonneg_right lie_adj_intertwining hpos.le
    _ = 108000 * e := by field_simp; norm_num
    _ ≤ Real.exp 100 * e := mul_le_mul_of_nonneg_right exp_100_lower_bound he0.le
    _ = e * Real.exp 100 := mul_comm _ _

private lemma exp_lower_bound_on_norm (τ : ℍ) (hτ : 2 ≤ τ.im) :
    Real.exp (2 * π * τ.im - 100) ≤ ‖modular_j_invariant_ratio τ‖ := by
  have hτ' : 1 / 2 ≤ τ.im := by linarith
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := discriminant_norm_upper_bound τ hτ'
  rw [hinv] at hD
  have discriminant_pos : 0 < ‖ModularForm.discriminant τ‖ := by
    have := discriminant_norm_lower_bound_valuation_height_bounds_5_2 τ hτ'
    exact lt_of_lt_of_le (by positivity) this
  have hE : 1 / 2 ≤ ‖ModularForm.E₄ τ‖ := by
    have h1 := e4_minus_one_bound τ hτ
    have h2 := norm_sub_norm_le (1 : ℂ) (ModularForm.E₄ τ)
    rw [norm_sub_rev] at h2
    simp only [norm_one] at h2
    linarith
  have lie_adj_intertwining : (1 / 2 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
  have lam_ge_hundred : (32 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) exp_100_lower_bound
  rw [norm_equals_e4_cubed_over_discriminant, Real.exp_sub, ← he]
  calc e / Real.exp 100 ≤ e / 32 := div_le_div_of_nonneg_left he0.le (by norm_num) lam_ge_hundred
    _ = (1 / 2) ^ 3 / (4 * e⁻¹) := by field_simp; norm_num
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (4 * e⁻¹) := div_le_div_of_nonneg_right lie_adj_intertwining (by positivity)
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_left (by positivity) discriminant_pos hD

theorem j_invariant_growth_bound_valuation_height_bounds_5_2 : j_invariant_growth_bound_valuation_height_bounds_5_3 := by
  intro τ hτ
  have hy := fundamental_domain_im_lower_bound hτ
  have hpi := Real.pi_pos
  have pi_le_four_2 := Real.pi_le_four
  have hnn : 0 ≤ log⁺ ‖modular_j_invariant_ratio τ‖ := Real.posLog_nonneg
  rw [abs_le]
  constructor
  ·
    rcases lt_or_ge τ.im 2 with h2 | h2
    · nlinarith
    · have ideal_restriction_norm_bound := exp_lower_bound_on_norm τ h2
      have j_pos : 0 < ‖modular_j_invariant_ratio τ‖ := lt_of_lt_of_le (Real.exp_pos _) ideal_restriction_norm_bound
      have nonvanishing_log_representation : 2 * π * τ.im - 100 ≤ Real.log ‖modular_j_invariant_ratio τ‖ := by
        rw [← Real.log_exp (2 * π * τ.im - 100)]
        exact Real.log_le_log (Real.exp_pos _) ideal_restriction_norm_bound
      have : Real.log ‖modular_j_invariant_ratio τ‖ ≤ log⁺ ‖modular_j_invariant_ratio τ‖ := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      linarith
  ·
    have bound_monotone_exponent := norm_upper_bound_fundamental_domain τ hy
    have nonvanishing_log_representation : Real.log ‖modular_j_invariant_ratio τ‖ ≤ 2 * π * τ.im + 100 := by
      rcases (norm_nonneg (modular_j_invariant_ratio τ)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; nlinarith
      · rw [← Real.log_exp (2 * π * τ.im + 100)]
        exact Real.log_le_log h0 bound_monotone_exponent
    have : log⁺ ‖modular_j_invariant_ratio τ‖ ≤ 2 * π * τ.im + 100 := by
      rw [Real.posLog_apply]
      exact max_le (by nlinarith) nonvanishing_log_representation
    linarith

end valuation_height_bounds_4
