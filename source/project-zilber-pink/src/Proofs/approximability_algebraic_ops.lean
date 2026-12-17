import Proofs.iterated_power_tower

set_option autoImplicit false
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds
namespace abs_le_iterated_F
variable {j R b : ℕ} {x y : ℝ}
theorem approx_of_leq_R (h : x ≤ R) (h0 : 0 ≤ x) : abs_le_iterated_F j R x := le_of_le_R h0 h
theorem bounded_div_instance (hx : abs_le_iterated_F j R x) (hy : abs_le_iterated_F j R y⁻¹) : abs_le_iterated_F (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem sub_2 (hx : abs_le_iterated_F j R x) (hy : abs_le_iterated_F j R y) : abs_le_iterated_F (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.Le_antitone (abs_neg y).le)
theorem approx_mul_inv (hx : abs_le_iterated_F j R x⁻¹) (hy : abs_le_iterated_F j R y⁻¹) : abs_le_iterated_F (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem approx_pow_inv (hx : abs_le_iterated_F j R x⁻¹) (hb : Le j R b) : abs_le_iterated_F (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem approx_div_inv (hy : abs_le_iterated_F j R y) (hx : abs_le_iterated_F j R x⁻¹) : abs_le_iterated_F (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.bounded_div_instance hx
theorem approx_sqrt (h : x ≤ R) : abs_le_iterated_F j R (Real.sqrt x) := le_of_le_R (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem approx_log (hx : abs_le_iterated_F j R x) (hy : abs_le_iterated_F j R x⁻¹) : abs_le_iterated_F (j + 1) R (Real.log x) := by
  refine (hx.implies_X.add hy.implies_X).Le_antitone (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end abs_le_iterated_F
variable {g M R n : ℕ} {x y : ℝ}
theorem approx_99_leq_E1 (hR : growth_param_conditions R) (h : abs_le_iterated_F 99 R x) : x ≤ E 1 R := ninety_nine_le_E_succ (k := 0) hR h
theorem approx_mul_leq_E_succ {k : ℕ} (hR : growth_param_conditions R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : abs_le_iterated_F 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (ninety_nine_le_E_succ hR ((abs_le_iterated_F.bounded_of_le (Le.le_of_le_R le_rfl)).mul h))
theorem min_inv_leq_R (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem growth_param_conditions.one_inv_leq_R (hR : growth_param_conditions R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem nat_lt_two_pow_approximation_growth_bounds (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem for_rationals {ι : Type} [Fintype ι] (hR : growth_param_conditions R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  le_one_of_le_enum hR (by rw [Fintype.card_prod]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
theorem card_sigma_le_bound (hR : growth_param_conditions R) (h : g ≤ R) : Fintype.card (fin_g_coproduct g) ≤ E 1 R :=
  le_one_of_le_enum hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
theorem card_sigma_product_le_bound (hR : growth_param_conditions R) (h : g ≤ R) : Fintype.card (fin_g_coproduct g × fin_g_coproduct g) ≤ E 1 R :=
  le_one_of_le_enum hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
theorem card_sigma_sum_le_bound (hR : growth_param_conditions R) (h : g ≤ R) : Fintype.card (fin_g_coproduct g × fin_g_coproduct g ⊕ fin_g_coproduct g × fin_g_coproduct g) ≤ E 1 R :=
  le_one_of_le_enum hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
theorem tower_step_bound {r a : ℕ} (hR : growth_param_conditions R) (h : Le 99 (iterated_power_tower_bounded_height_finiteness (99 * r) R) a) : a ≤ iterated_power_tower_bounded_height_finiteness (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← polynomial_ring_hom_composition]; exact h (hR.iterated_power_tower_bounded_height_finiteness _)
theorem tower_le_exp_two (h : n ≤ E 1 R) : iterated_power_tower_bounded_height_finiteness n R ≤ E 2 R := (iterated_op_monotone h R).trans (mono_right_2 _ (E_geq_R_monotone_lower_bound 1 R))
theorem graph_properties (G : good_function_structure_probabilistic_independence_bounds g M R) : growth_param_conditions R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((iterated_op_monotone (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((iterate_extensive _ _).trans h)⟩
  exact (show 65536 = iterated_power_tower_bounded_height_finiteness 2 4 by norm_num [iterated_power_tower_bounded_height_finiteness]).trans_le (mono_right_2 2 (by omega))
theorem graph_spectral_bound (G : good_function_structure_probabilistic_independence_bounds g M R) : ∃ c C δ : ℝ, c = 1 / N.truncated_composition_in_kernel g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (all_valid_partitions_finset g M) ∧
    (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : triplet_structure g, hermite_reduction_conditions c τ → (∃ i, δ ≤ ‖rational_theta_series M τ i‖) ∧ (∀ i, ‖rational_theta_series M τ i‖ ≤ C) ∧
      ∀ T ∈ all_valid_partitions_finset g M, ‖∏ i ∈ T, rational_theta_series M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (graph_properties G).1.one_inv_leq_R
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.positivity_siegel_theta_bound_2 g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end approximation_growth_bounds
