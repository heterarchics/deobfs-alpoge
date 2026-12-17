module
public import Proofs.quadratic_height_bound

@[expose] public section

namespace valuation_height_bounds_4.valuation_log_height_conjectures

open NumberField IsDedekindDomain Polynomial WithZero

section Congruence

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R Γ₀)

private theorem valuation_power_difference_lt_one [Nontrivial Γ₀] {x y : R} (hx : v x ≤ 1)
    (hy : v y ≤ 1) (hxy : v (x - y) < 1) (n : ℕ) : v (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hx).trans_lt ih
    · exact (mul_le_of_le_one_right' ((v.map_pow _ _).trans_le (pow_le_one' hy _))).trans_lt hxy

private theorem valuation_polynomial_eval_bounded_computable_height_bounds_2 {P : R[X]} (hP : ∀ k, v (P.coeff k) ≤ 1) {x : R}
    (hx : v x ≤ 1) : v (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine v.map_sum_le fun k _ ↦ ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP k) (pow_le_one' hx _)

private theorem valuation_polynomial_diff_lt_one [Nontrivial Γ₀] {P : R[X]}
    (hP : ∀ k, v (P.coeff k) ≤ 1) {x y : R} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x - y) < 1) :
    v (P.eval x - P.eval y) < 1 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun k _ ↦ ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (hP k)).trans_lt (valuation_power_difference_lt_one v hx hy hxy k)

end Congruence

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem log_negative_for_lt_one {x : ℤᵐ⁰} (hx0 : x ≠ 0) (hx : x < 1) : log x < 0 :=
  (log_lt_iff_lt_exp hx0).2 (by simpa using hx)

private theorem log_nonpositive_for_le_one {x : ℤᵐ⁰} (hx : x ≤ 1) : log x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (log_le_iff_le_exp hx0).2 (by simpa using hx)

private theorem valuation_log_neg_at_least_one {y : F} (hy0 : y ≠ 0) (hy : v.valuation F y < 1) :
    1 ≤ valuation_log_neg_valuation_log_height_conjectures v y := by
  have := log_negative_for_lt_one ((Valuation.ne_zero_iff _).2 hy0) hy
  rw [valuation_log_neg_valuation_log_height_conjectures]
  omega

private theorem log_valuation_mul_square {x y r : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = r ^ 2) :
    log (v.valuation F x) + log (v.valuation F y) = 2 * log (v.valuation F r) := by
  have hxy := congrArg (fun t ↦ log (v.valuation F t)) h
  simp only [map_mul, map_pow, log_pow, nsmul_eq_mul] at hxy
  rw [log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)] at hxy
  exact_mod_cast hxy

private theorem galois_valuation_dichotomy {τ : F ≃ₐ[ℚ] F} {A B : F[X]} {z a : F}
    (ha : v.valuation F a ≤ 1) (comm_cond : v.valuation F (τ a) ≤ 1)
    (hA : ∀ k, v.valuation F (A.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (h_analytic_on_ball : bilinear_eval_form A B a (τ a) = 0) (hsq : ∃ q : ℚ, (z - a) * τ (z - a) = (q : F) ^ 2)
    (hza : z ≠ a) (add_order_eq_n : log (v.valuation F (z - a)) = -1) :
    1 < v.valuation F (τ z) ∨ v.valuation F (bilinear_eval_form A B z (τ z)) < 1 := by
  obtain ⟨q, hq⟩ := hsq
  have g_nonzero_tau : τ (z - a) ≠ 0 := (map_ne_zero τ).2 (sub_ne_zero.2 hza)
  have heven := log_valuation_mul_square v (sub_ne_zero.2 hza) g_nonzero_tau hq
  rw [map_sub τ] at heven
  rcases lt_trichotomy (v.valuation F (τ z - τ a)) 1 with hlt | heq | hgt
  · right
    have h_val_lt_one_7 : v.valuation F (z - a) < 1 := by
      have h := (log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hza))).1
        (show log (v.valuation F (z - a)) < 0 by omega)
      simpa using h
    have h_nonvanish_2 : v.valuation F (τ z) ≤ 1 := by
      simpa using Valuation.map_add_le _ hlt.le comm_cond
    have hL : bilinear_eval_form A B z (τ z) = (z - a) * A.eval (τ z) +
        a * (A.eval (τ z) - A.eval (τ a)) + (B.eval (τ z) - B.eval (τ a)) := by
      rw [← sub_zero (bilinear_eval_form A B z (τ z)), ← h_analytic_on_ball, bilinear_eval_form, bilinear_eval_form]
      ring
    rw [hL]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (valuation_polynomial_eval_bounded_computable_height_bounds_2 _ hA h_nonvanish_2)).trans_lt h_val_lt_one_7
    · rw [map_mul]
      exact (mul_le_of_le_one_left' ha).trans_lt
        (valuation_polynomial_diff_lt_one _ hA h_nonvanish_2 comm_cond hlt)
    · exact valuation_polynomial_diff_lt_one _ hB h_nonvanish_2 comm_cond hlt
  · rw [heq, log_one] at heven
    omega
  · left
    by_contra h
    exact absurd hgt (not_lt.2 (Valuation.map_sub_le _ (not_lt.1 h) comm_cond))

open scoped Classical in
theorem valuation_height_bound_result : valuation_height_bound_statement := by
  intro F _ _ τ M p A B v z hR _ hA hB hL hsq h_coord ps_eq_z third_component_6
  have h_has_fderiv_2 : ∀ i, p i ∈ orbit_union_finset τ p := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h_tau_mem_orbit : ∀ i, τ (p i) ∈ orbit_union_finset τ p := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j ↦ τ (p j)) (Finset.mem_univ i))
  have hS : 0 ≤ ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p,
      (if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have norm_nonneg_z : 0 ≤ (if 1 < v.valuation F z then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
  have if_nonneg : 0 ≤ (if 1 < v.valuation F (τ z) then (1 : ℝ) else 0) :=
    ite_nonneg zero_le_one le_rfl
  have l_pos : (0 : ℝ) ≤ valuation_log_neg_valuation_log_height_conjectures v (bilinear_eval_form A B z (τ z)) := Nat.cast_nonneg _
  have sum_abs_nonneg : (0 : ℝ) ≤ ∑ i, (valuation_log_neg_valuation_log_height_conjectures v (z - p i) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hz : 1 < v.valuation F z
  · simp only [hz, ↓reduceIte]
    linarith
  obtain ⟨ρ, h_rho_bound_4, hρ⟩ := third_component_6.resolve_left hz
  by_cases padic_norm_le_one : ρ ∈ Finset.univ.image p
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 padic_norm_le_one
    have hzi : z ≠ p i := fun h ↦ h_coord (h ▸ h_has_fderiv_2 i)
    have hi : (valuation_log_neg_valuation_log_height_conjectures v (z - p i) : ℝ) ≤ ∑ j, (valuation_log_neg_valuation_log_height_conjectures v (z - p j) : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (valuation_log_neg_valuation_log_height_conjectures v (z - p j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have h1 := valuation_log_neg_at_least_one v (sub_ne_zero.2 hzi) hρ
    by_cases h2 : 2 ≤ valuation_log_neg_valuation_log_height_conjectures v (z - p i)
    · have h2' : (2 : ℝ) ≤ valuation_log_neg_valuation_log_height_conjectures v (z - p i) := by exact_mod_cast h2
      linarith
    have add_order_eq_n : log (v.valuation F (z - p i)) = -1 := by
      have := log_nonpositive_for_le_one hρ.le
      rw [valuation_log_neg_valuation_log_height_conjectures] at h1 h2
      omega
    rcases galois_valuation_dichotomy v (hR _ (h_has_fderiv_2 i)) (hR _ (h_tau_mem_orbit i)) hA hB (hL i) (hsq i) hzi
      add_order_eq_n with h_nonvanish_2 | h_fderiv_dot
    · simp only [h_nonvanish_2, ↓reduceIte]
      linarith
    · have h_coeff_eq_11 : (1 : ℝ) ≤ valuation_log_neg_valuation_log_height_conjectures v (z - p i) := by exact_mod_cast h1
      have complexification_tensor_lift : (1 : ℝ) ≤ valuation_log_neg_valuation_log_height_conjectures v (bilinear_eval_form A B     z (τ z)) := by
        exact_mod_cast valuation_log_neg_at_least_one v ps_eq_z h_fderiv_dot
      linarith
  · have rho_cont_diff := Finset.single_le_sum
      (f := fun ρ ↦ if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0)
      (fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (Finset.mem_sdiff.2 ⟨h_rho_bound_4, padic_norm_le_one⟩)
    simp only [hρ, ↓reduceIte] at rho_cont_diff
    linarith

end valuation_height_bounds_4.valuation_log_height_conjectures
