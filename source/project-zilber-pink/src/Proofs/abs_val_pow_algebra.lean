import Proofs.bilinear_deriv_chain
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer
open Real (posLog)
variable {g M : ℕ}

section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E : ℝ} {n m : ℕ} {a b : k}
def abs_val_le_pow (v : AbsoluteValue k ℝ) (E : ℝ) (n : ℕ) (a : k) : Prop := v a ≤ E ^ n
theorem abs_val_le_pow.mul (ha : abs_val_le_pow v E n a) (hb : abs_val_le_pow v E m b) : abs_val_le_pow v E (n + m) (a * b) := by
  rw [abs_val_le_pow, map_mul, pow_add]; exact mul_le_mul ha hb (v.nonneg _) ((v.nonneg _).trans ha)
theorem abs_val_le_pow.pow (ha : abs_val_le_pow v E m a) (n : ℕ) : abs_val_le_pow v E (m * n) (a ^ n) := by
  rw [abs_val_le_pow, map_pow, pow_mul]; exact pow_le_pow_left₀ (v.nonneg _) ha n
theorem abs_val_le_pow.neg_2 (ha : abs_val_le_pow v E n a) : abs_val_le_pow v E n (-a) := (v.map_neg a).trans_le ha
variable (h1 : 1 ≤ E) (hE : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include h1
theorem abs_val_le_pow.mono (ha : abs_val_le_pow v E n a) (h : n ≤ m) : abs_val_le_pow v E m a := le_trans ha (pow_le_pow_right₀ h1 h)
theorem abs_val_le_pow.integrable_zero_2 : abs_val_le_pow v E n 0 := v.map_zero.trans_le (by positivity)
include hE
theorem abs_val_le_pow.add (ha : abs_val_le_pow v E n a) (hb : abs_val_le_pow v E n b) : abs_val_le_pow v E (n + 1) (a + b) :=
  (hE a b).trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (max_le ha hb) (zero_le_one.trans h1))
theorem abs_val_le_pow.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {f : ι → k} (h : ∀ i, abs_val_le_pow v E n (f i)) (s : Finset ι) : abs_val_le_pow v E (n + s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact .integrable_zero_2 h1
  | cons i s _ ih => rw [Finset.sum_cons, Finset.card_cons]; exact abs_val_le_pow.add h1 hE (abs_val_le_pow.mono h1 (h i) le_self_add) ih
theorem abs_val_le_pow.linear_combination_of_evaluations {H κ : Type} [Fintype H] [DecidableEq κ] {w : H → k} {y : κ → k} (hw : ∀ η, abs_val_le_pow v E 0 (w η))
    (hy : ∀ e, abs_val_le_pow v E 0 (y e)) (i j : H → κ) (c : κ) : abs_val_le_pow v E (1 + Fintype.card H) (linear_combination_of_evaluations w i j y c) :=
  have t : ∀ (p : Prop) [Decidable p] e, abs_val_le_pow v E 0 (if p then y e else 0) := fun p _ e => by
    split_ifs; exacts [hy e, .integrable_zero_2 h1]
  abs_val_le_pow.height_sum_le_bounded_arithmetic_instances_3 h1 hE (fun η => (hw η).mul (abs_val_le_pow.add h1 hE (t _ _) (t _ _))) _
end

theorem matrix_factorization_bound_theta_galois_valuation_bounds (h4 : 4 ∣ M) (h : 0 < M) : ∃ n : ℕ, ∀ τ ∈ symm_implies g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : separating_model_data g M) z
    (u x : separating_model_data g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → rational_theta_series M τ c₀ ≠ 0 → diagonal_torus_element_root_group_frobenius M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = growth_factor_growth_sequence_moments M c₀ τ c ∧ φ (x c) = diagonal_torus_element_root_group_frobenius M τ c z / diagonal_torus_element_root_group_frobenius M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
    (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (separating_model_data g M) (separating_model_data g M) k,
      (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
      ∀ w b, directional_log_derivative M τ c₀ 0 w b = ∑ c, φ (A b c) * directional_log_derivative M τ c₁ z w c := by
  refine ⟨g + g + 7 + 2 * Fintype.card (fin_g_coproduct g → Fin 2), fun τ hτ k _ φ c₀ c₁ z u x v κ ζ hζ z0 integer_matrix_one hx kappa_witness hκ => ?_⟩
  choose hu hx pair_set_bounded_dependence_structure using hx
  rw [Real.exp_nat_mul]
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))) = E := ⟨_, rfl⟩
  have p0 := @Real.posLog_nonneg
  have s0 := fun e => Finset.single_le_sum (f := fun e => posLog (v (u e)) + posLog (v (u e)⁻¹))
    (fun e _ => add_nonneg p0 p0) (Finset.mem_univ e)
  generalize ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹)) = S at s0 hE ⊢
  have s1 := (add_nonneg p0 p0).trans (s0 c₀)
  have aeval_composition_eval_inverse : ∀ a, posLog (v a) ≤ κ + posLog (v 2⁻¹) + S → abs_val_le_pow v E 1 a := fun a b => ((Real.le_exp_log _).trans
    (Real.exp_le_exp.2 ((le_max_right _ _).trans b))).trans (hE.trans (pow_one E).symm).le
  have h1 : 1 ≤ E := hE ▸ Real.one_le_exp (add_nonneg (add_nonneg kappa_witness p0) s1)
  have hA : ∀ p q, v (p + q) ≤ E * max (v p) (v q) := fun p q => (hκ p q).trans (mul_le_mul_of_nonneg_right
    (hE ▸ Real.exp_le_exp.2 (by linarith [@p0 (v 2⁻¹)])) ((v.nonneg _).trans (le_max_left _ _)))
  have k_leq_R_bound := aeval_composition_eval_inverse 2⁻¹ (by linarith)
  have bu := fun e => aeval_composition_eval_inverse (u e) (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e)⁻¹)])
  have bi := fun e => aeval_composition_eval_inverse (u e)⁻¹ (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e))])
  replace pair_set_bounded_dependence_structure : ∀ c, abs_val_le_pow v E 0 (x c) := fun c => (pair_set_bounded_dependence_structure c).trans (pow_zero E).ge
  have bounded_by_rho : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have fin2_to_int_embedding : ∀ n : ℕ, abs_val_le_pow v E 0 (ζ ^ n) := fun n => by
    rw [abs_val_le_pow, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, exp_pow_eq_exp_mul_theta_galois_valuation_bounds, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (exp_int_one 1)), map_one]),
      one_pow, pow_zero]
  rw [hE]
  choose q q_bracket_bound pm_identity using fun a b => zmod_char_group_homomorphism h4 h hτ (vec_to_int a + vec_to_int b + vec_to_int c₀)
  choose n p H using fun a b => sum_k_n_le_F_R h4 h a b (q a b) c₀ (pm_identity a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (diagonal_torus_element_root_group_frobenius M τ c₁ t) (diagonal_torus_element_root_group_frobenius M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : separating_model_data g M → k, ∀ a, φ (y a) = 2 ^ g * diagonal_torus_element_root_group_frobenius M τ a (z + z) * rational_theta_series M τ c₀ ^ 3 / diagonal_torus_element_root_group_frobenius M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := q_bracket_bound a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, scaled_theta_zero_z_eq, growth_factor_growth_sequence_moments]
        field_simp⟩
  obtain ⟨n', p', D⟩ := union_fourth_power (.trans ⟨2, rfl⟩ h4) h (a := vec_to_int c₁) (b := vec_to_int c₁) (c := vec_to_int c₁) (d := -vec_to_int c₁) (s := vec_to_int c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [scaled_theta_neg_symmetry, add_neg_cancel, neg_zero, scaled_theta_zero_z_eq, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero integer_matrix_one integer_matrix_one) integer_matrix_one) integer_matrix_one)),
      map_sum, eq_comm, div_eq_iff (by simpa using integer_matrix_one), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, growth_factor_growth_sequence_moments, inv_pow, pow_add]
    field_simp)
  have : Nonempty (separating_model_data g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have y0_in_domain_X : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : abs_val_le_pow v E (1 * (g + g) + 3 + Fintype.card (fin_g_coproduct g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact abs_val_le_pow.height_sum_le_bounded_arithmetic_instances_3 h1 hA (fun η => (((((k_leq_R_bound.pow _).mul (fin2_to_int_embedding _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : separating_model_data g M → separating_model_data g M → k := fun b =>
    linear_combination_of_evaluations (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, abs_val_le_pow v E (1 + Fintype.card (fin_g_coproduct g → Fin 2)) (L b c) := fun b => abs_val_le_pow.linear_combination_of_evaluations h1 hA (fun η => (fin2_to_int_embedding _).mul ((pair_set_bounded_dependence_structure _).mul (pair_set_bounded_dependence_structure _))) pair_set_bounded_dependence_structure _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    abs_val_le_pow.mono h1 (bi'.mul (abs_val_le_pow.add h1 hA (abs_val_le_pow.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).neg_2))
      (by omega), fun w b => ?_⟩
  have power_p_minus_one_in_closure := (scaled_theta_zero_z_eq τ c₀).trans_ne z0
  have := row_update_pair (κ := growth_factor_growth_sequence_moments M c₀ τ (q a b)) (κ' := growth_factor_growth_sequence_moments M c₀ τ (q a c₀)) (theta_quotient_has_deriv_at_zero hτ w power_p_minus_one_in_closure b)
    (deriv_of_product_sum _ (p a b · 0) (p a b · 1) (theta_quotient_has_deriv_at_zero hτ w integer_matrix_one)) (deriv_of_product_sum _ (p a c₀ · 0) (p a c₀ · 1) (theta_quotient_has_deriv_at_zero hτ w integer_matrix_one)) (by
      filter_upwards [unit_eigenvalue_nonzero hτ w integer_matrix_one, unit_eigenvalue_nonzero hτ w power_p_minus_one_in_closure] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, scaled_theta_zero_z_eq, growth_factor_growth_sequence_moments] at this
  have one_le_y_x := (map_ne_zero φ).2 y0_in_domain_X
  have e : 2 ^ g * (diagonal_torus_element_root_group_frobenius M τ a (z + z) * rational_theta_series M τ c₀ * rational_theta_series M τ (q a c₀) * rational_theta_series M τ c₀) / (diagonal_torus_element_root_group_frobenius M τ c₁ z ^ 2 * diagonal_torus_element_root_group_frobenius M τ c₁ z ^ 2) =
      φ (y a) * (rational_theta_series M τ (q a c₀) / rational_theta_series M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, ring_hom_commutes_with_bilinear_sum, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, growth_factor_growth_sequence_moments]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (q_bracket_bound a c₀) z0)).2 this]
  have := q_bracket_bound a b
  have := q_bracket_bound a c₀
  field_simp
  ring

end theta_series_lie_algebra.compatible_complex_real_algebra_structure
