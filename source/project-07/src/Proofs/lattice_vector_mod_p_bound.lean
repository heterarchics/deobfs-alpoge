module
public import Proofs.theta_series_modular_lift

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix UpperHalfPlane

namespace coordinate_lift_mod_p

private lemma coordinate_bound_from_dot_product {v : Fin 3 → ℤ} (boolean_component_weight : v ⬝ᵥ v ≤ 38) (i : Fin 3) : |v i| ≤ 6 := by
  simp only [dotProduct, Fin.sum_univ_three] at boolean_component_weight
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_self_nonneg (v 1)
  have h2 := mul_self_nonneg (v 2)
  have hi : v i * v i ≤ 38 := by fin_cases i <;> simp <;> nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma lift_injective_mod_p {p : ℕ} (hp : 20 ≤ p) {v w : Fin 3 → ℤ} (boolean_component_weight : v ⬝ᵥ v ≤ 38)
    (hw : w ⬝ᵥ w ≤ 38) (h : (fun i => (v i : ZMod p)) = fun i => (w i : ZMod p)) : v = w := by
  funext i
  have hd : (p : ℤ) ∣ w i - v i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
  have tendsto_v := coordinate_bound_from_dot_product boolean_component_weight i
  have hwi := coordinate_bound_from_dot_product hw i
  have hlt : |w i - v i| < p := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp
    rw [abs_lt] at *; rw [abs_le] at tendsto_v hwi; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hd hlt]

private lemma existence_nonvanishing_mod_p (h : q_expansion_exists) {p n : ℕ} [Fact p.Prime]
    {κ : (Fin 3 → ℤ) → ℤ} (hp : 20 ≤ p) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    (hκ : is_valid_theta_kernel n κ) (v₀ : Fin 3 → ℤ) (boolean_component_weight : v₀ ⬝ᵥ v₀ = 2 * n) (reduction_coordinate_height_dichotomy : (6 : ℤ) ∣ ∑ i, v₀ i) :
    ∃ (x : Fin 3 → ZMod p) (τ : ℍ), theta_series_mod_p κ τ x ≠ 0 := by
  have h_pow_mono_2 : (2 * n : ℤ) ≤ 38 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨b, hb, corollary_Q⟩ := h p n κ hp hn hκ (fun i => (v₀ i : ZMod p))
  have b_zero_eq : b 0 = κ v₀ := by
    rw [corollary_Q, finsum_eq_single _ v₀]
    · rw [finsum_eq_if, ite_eq_left ⟨boolean_component_weight, rfl⟩]
    · intro w hw
      rw [finsum_eq_if, ite_eq_right]
      rintro ⟨exists_lift_with_decomposition, hwx⟩
      exact hw (lift_injective_mod_p hp (exists_lift_with_decomposition ▸ h_pow_mono_2) (boolean_component_weight ▸ h_pow_mono_2) hwx)
  have h_nonneg_expression : κ v₀ ≠ 0 := by
    intro h0
    have := hκ.1 v₀
    rw [ite_eq_left ⟨reduction_coordinate_height_dichotomy, by rw [boolean_component_weight]⟩, h0] at this
    norm_num at this
  refine ⟨fun i => (v₀ i : ZMod p), ?_⟩
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ τ : ℍ, HasSum (fun m => (b m : ℂ) • Function.Periodic.qParam p τ ^ m)
      ((fun _ : ℍ => (0 : ℂ)) τ) := by
    intro τ
    simpa [smul_eq_mul, cubic_diophantine_bound_for_helper_fn τ] using (hb τ).2
  have ht := tendsto_atImInfty_of_hasSum_qExpansion hpos hsum
  have h_val_bound_8 : ((b 0 : ℤ) : ℂ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact h_nonneg_expression (by rw [← b_zero_eq]; exact_mod_cast h_val_bound_8)

end coordinate_lift_mod_p

open coordinate_lift_mod_p in
theorem main_result_41 (h : q_expansion_exists) : nonvanishing_of_theta_type_function := by
  intro p n _ κ hp hn hκ
  rcases hn with rfl | rfl | rfl | rfl
  · exact existence_nonvanishing_mod_p h hp (by norm_num) hκ ![1, -1, 0] (by decide) (by decide)
  · exact existence_nonvanishing_mod_p h hp (by norm_num) hκ ![3, 2, 1] (by decide) (by decide)
  · exact existence_nonvanishing_mod_p h hp (by norm_num) hκ ![4, -3, -1] (by decide) (by decide)
  · exact existence_nonvanishing_mod_p h hp (by norm_num) hκ ![6, 1, -1] (by decide) (by decide)

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
