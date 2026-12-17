module
public import Proofs.binary_form_height_bound
public import Proofs.valuation_height_properties
public import Proofs.valuation_height_decay
public import Proofs.height_extension_invariance_2
public import Proofs.fiber_height_one_primes
public import Proofs.root_in_number_field

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_integral_element_bounded (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private theorem valuation_bound_for_non_member {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {z : F} (h : rth_power_unit_outside_set S m z) {v : HeightOneSpectrum (𝓞 F)} (boolean_component_weight : v ∉ S)
    (hz : v.valuation F z < 1) : v.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨w, hw0, hw⟩ := h v boolean_component_weight
  have hvw : v.valuation F w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  have hz' : v.valuation F z = v.valuation F w ^ m := by
    rw [map_div₀, map_pow] at hw
    exact (div_eq_one_iff_eq (pow_ne_zero _ hvw)).mp hw
  rw [hz'] at hz ⊢
  have hlt : v.valuation F w < 1 := by
    by_contra independent_on_Z
    rw [not_lt] at independent_on_Z
    exact absurd hz (not_lt.mpr (one_le_pow_of_one_le' independent_on_Z m))
  have hle : v.valuation F w ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log hvw] at hlt ⊢
    rw [WithZero.exp_lt_one_iff] at hlt
    rw [WithZero.exp_le_exp]
    omega
  calc v.valuation F w ^ m ≤ WithZero.exp (-1) ^ m := pow_le_pow_left' hle m
    _ = WithZero.exp (-(m : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp

theorem quarter_valuation_implies_two_power_height_bound : valuation_extension_quarter_implies_two_mth_power_bound := by
  classical
  intro d A hA F _ _ hd S m e₁ e₂ x hm he₁ he₂ he hx hx₁ hx₂ hp₁ hp₂
  set δ := e₂ - e₁ with hδ
  have h_delta_nonneg : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  set ξ := (x - e₁) / δ with hξ
  have xi_ne_zero : ξ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁) h_delta_nonneg
  have h_xi_sub_one : ξ - 1 = (x - e₂) / δ := by
    rw [hξ, div_sub_one h_delta_nonneg, hδ]
    ring
  have h_val_bound_8 : ξ ≠ 1 := by
    intro h
    have : (x - e₂) / δ = 0 := by rw [← h_xi_sub_one, h, sub_self]
    exact div_ne_zero (sub_ne_zero.mpr hx₂) h_delta_nonneg this
  have term_bqtula : x = e₁ + ξ * δ := by
    rw [hξ, div_mul_cancel₀ _ h_delta_nonneg]
    ring
  set T := S ∪ support_finset δ with hT
  have h_delta_v_le : ∀ v ∉ T, v.valuation F δ = 1 := by
    intro v boolean_component_weight
    simp only [hT, Finset.mem_union, not_or] at boolean_component_weight
    by_contra h
    exact boolean_component_weight.2 ((mem_support_iff_valuation_ne_one h_delta_nonneg).mpr h)
  have hST : ∀ v ∉ T, v ∉ S := fun v boolean_component_weight h_mem_set_4 => boolean_component_weight (Finset.mem_union_left _ h_mem_set_4)
  have hsub : ∀ v ∉ T, ∀ e : F, IsIntegral ℤ e → v.valuation F (x - e) ≤ 1 := by
    intro v boolean_component_weight e coroot_commutes_with_other_e
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (hx v (hST v boolean_component_weight)) (valuation_integral_element_bounded v coroot_commutes_with_other_e))
  have canonical_eq_scalar : ∀ v ∉ T, v.valuation F ξ = v.valuation F (x - e₁) := by
    intro v boolean_component_weight
    rw [hξ, map_div₀, h_delta_v_le v boolean_component_weight, div_one]
  have h_valuation_eq_3 : ∀ v ∉ T, v.valuation F (ξ - 1) = v.valuation F (x - e₂) := by
    intro v boolean_component_weight
    rw [h_xi_sub_one, map_div₀, h_delta_v_le v boolean_component_weight, div_one]
  have hm0 : 0 < m := by omega
  set r : ℕ := ⌈ht ξ⌉₊ + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have h_normalized_height_2 := height_bound_with_valuation_decay xi_ne_zero h_val_bound_8 T m m r hm0 hm0 hr0
    (fun v boolean_component_weight h => by
      rw [canonical_eq_scalar v boolean_component_weight] at h ⊢
      exact valuation_bound_for_non_member hp₁ (hST v boolean_component_weight) h)
    (fun v boolean_component_weight h => by
      rw [canonical_eq_scalar v boolean_component_weight] at h
      exact absurd (hsub v boolean_component_weight e₁ he₁) (not_le.mpr h))
    (fun v boolean_component_weight h => by
      rw [h_valuation_eq_3 v boolean_component_weight] at h ⊢
      exact valuation_bound_for_non_member hp₂ (hST v boolean_component_weight) h)
  have h_height_bound_19 := height_elem_nonneg ξ
  have ht_nonneg_height_degree_bounds_3 := height_elem_nonneg e₁
  have ht_height_degree := height_elem_nonneg e₂
  have zero_in_s := nonneg_valuation_height_bounds_5_2 S
  have h_last_bound : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l_ne_one : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have m_ge_three : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : ht ξ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr0), hr]
    push_cast
    linarith [Nat.le_ceil (ht ξ)]
  have ht_div_m_le_div3 : ht ξ / m ≤ ht ξ / 3 := div_le_div_of_nonneg_left h_height_bound_19 (by norm_num) m_ge_three
  have ht_shift_bound : ht (ξ - 1) ≤ ht ξ + Real.log 2 := by
    simpa using ht_sub_le ξ 1
  have h_log_bound_22 : ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / 3 := by
    calc ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / m := by gcongr
      _ ≤ (ht ξ + Real.log 2) / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) m_ge_three
  have h_delta_witness : ht δ ≤ ht e₂ + ht e₁ + Real.log 2 := ht_sub_le e₂ e₁
  have h_t_upper_bound : sum_log_abs_norm_valuation_height_bounds_5 T ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht δ :=
    le_trans (union_le_x _ _) (by linarith [support_sum_le_two_height δ])
  have habc := hA F hd ξ xi_ne_zero h_val_bound_8
  have hxh : ht x ≤ ht e₁ + ht ξ + ht δ + Real.log 2 := by
    rw [term_bqtula]
    linarith [height_add_le_log2_add_height_bound_algebraic_independence e₁ (ξ * δ), height_mul_le_add_height_bound_algebraic_independence ξ δ]
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have leading_coeff_abs_pos := abs_nonneg A
  nlinarith [mul_nonneg leading_coeff_abs_pos ht_nonneg_height_degree_bounds_3, mul_nonneg leading_coeff_abs_pos ht_height_degree, mul_nonneg leading_coeff_abs_pos zero_in_s,
    mul_nonneg leading_coeff_abs_pos hD]

end valuation_height_bounds_4
