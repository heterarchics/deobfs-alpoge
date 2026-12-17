module
public import Proofs.sc_parameter_definitions
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_bounds_3
public import Proofs.sc_coefficient_bounds

@[expose] public section
open Filter
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.sc_bound {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) : (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [epsilon_bound_v2, Real.coe_toNNReal', max_le_iff, hi_embedding]
  exact ⟨by nlinarith, by positivity⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.asymptotic_event_properties {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ r : ℕ, (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.sc_J_pow_floor C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.sc_J_pow_floor C₀ + 1 ∧
      ∀ p : divisibility_constraints_full C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.sc_J_pow_floor C₀ + 1 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_log_J_le_scale,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 80 60 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 16 52 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 8 20 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 8 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t (3 * C₀ + 1) 1 (bounded_height_framework_2.schanuel_constants_2.three_x_plus_one_le_T (C₀ : ℝ)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))]
    with s h_log_norm_eq_2 hl h₁ h₂ h₃ left_kernel_of_one_minus_eps nonvanishing_log_representation r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [eta_lam_product_formula pos.le, mul_assoc, sc_coefficient_shift pos 0 16, Sc.sc_inv_lam_pow_c, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.sc_J_pow_floor C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.sc_J_pow_floor C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.sc_J_pow_floor C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.sc_J_pow_floor C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity)).trans (by simpa using nonvanishing_log_representation)
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.sc_J_pow_floor C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.sc_J_pow_floor C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact left_kernel_of_one_minus_eps.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.sc_J_pow_floor C₀ + 1 := low
    exact_mod_cast this
end entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
