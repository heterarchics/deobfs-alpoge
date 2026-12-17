module
public import Proofs.divisor_height_bound
public import Proofs.factor_coefficient_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def height_bound_function_valuation_height_bounds_5 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

theorem height_bound_monotone_valuation_height_bounds_5_2 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    height_bound_function_valuation_height_bounds_5 e H ≤ height_bound_function_valuation_height_bounds_5 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) (Nat.pow_le_pow_left hH 3)

private theorem pow_two_primrec : Primrec fun e : ℕ => 2 ^ e := by
  have h := Primrec.nat_iterate (f := fun e : ℕ => e) (g := fun _ : ℕ => 1) (h := fun _ x : ℕ => 2 * x)
    Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)
  refine h.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem height_bound_primrec_valuation_height_bounds_5_2 : Primrec₂ height_bound_function_valuation_height_bounds_5 := by
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (pow_two_primrec.comp Primrec.fst)
    (Primrec.succ.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hH hH) hH)
  exact h.of_eq fun p => by simp only [height_bound_function_valuation_height_bounds_5, Nat.succ_eq_add_one]; ring

private theorem exists_integer_poly_lift_valuation_height_bounds_5 {P : ℚ[X]} {e H : ℕ} (h : poly_bounded_coeffs P e H) :
    ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = P ∧ ∀ i, |A.coeff i| ≤ (H : ℤ) := by
  obtain ⟨A, hA⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨z, h_mem_12, hz⟩ := h.2 i
  have hc := congrArg (fun p => p.coeff i) hA
  simp only [coeff_map, eq_intCast] at hc
  have : A.coeff i = z := by exact_mod_cast hc.trans hz.symm
  rw [this]
  exact h_mem_12

theorem quotient_height_bound_valuation_height_bounds_5 {f q G : ℚ[X]} {e H : ℕ} (h_min_spec : G ≠ 0) (hf : poly_cleared_bounded f e H) (hG : poly_cleared_bounded G e H)
    (h : f * q = G) : poly_cleared_bounded q e (height_bound_function_valuation_height_bounds_5 e H) := by
  obtain ⟨a, ha0, hom_component_ne_zero, hfz⟩ := hf
  obtain ⟨b, corollary_Q, h_b_dvd_h, h_last_component_4⟩ := hG
  obtain ⟨F, hF, hFH⟩ := exists_integer_poly_lift_valuation_height_bounds_5 hfz
  obtain ⟨B, hB, b_lt_h⟩ := exists_integer_poly_lift_valuation_height_bounds_5 h_last_component_4
  set φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast corollary_Q.ne'
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; exact h_min_spec (by simp [← h])
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 ha') rational_in_zmultiples_implies_zero (by rw [← hF, Polynomial.map_zero])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 hb') h_min_spec (by rw [← hB, Polynomial.map_zero])
  set κ := F.content
  set F₀ := F.primPart
  have h_nonneg_expression : κ ≠ 0 := fun h0 => hF0 (content_eq_zero_iff.1 h0)
  have h_log_cubed_nonneg : 0 ≤ κ := Int.nonneg_of_normalize_eq_self normalize_content
  have h_pos_witness : F₀.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 (primPart_ne_zero F)
  have e1 : F.map φ = C (κ : ℚ) * F₀.map φ := by
    conv_lhs => rw [eq_C_content_mul_primPart F]
    simp [φ]
    rfl
  have bilinear_form_add_left_pointwise_product_bilinear_shift : f = C ((κ : ℚ) / a) * F₀.map φ := by
    have hc : C (a : ℚ) * f = C (κ : ℚ) * F₀.map φ := by rw [← hF, e1]
    calc f = C ((a : ℚ)⁻¹) * (C (a : ℚ) * f) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha', C_1, one_mul]
      _ = _ := by rw [hc, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have log_height_division_bound : B.map φ = F₀.map φ * (C ((κ : ℚ) * b / a) * q) := by
    rw [hB, ← h, bilinear_form_add_left_pointwise_product_bilinear_shift, show (κ : ℚ) * b / a = κ / a * b by ring, C_mul]
    ring
  obtain ⟨R, hR⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F₀ B (isPrimitive_primPart F)).2
    ⟨_, log_height_division_bound⟩
  have hR' : R.map φ = C ((κ : ℚ) * b / a) * q :=
    mul_left_cancel₀ h_pos_witness (by rw [← Polynomial.map_mul, ← hR, log_height_division_bound])
  have r_nonneg : R ≠ 0 := by rintro rfl; exact hB0 (by rw [hR, mul_zero])
  have h_choice_2 : B.natDegree ≤ e := by
    have := h_last_component_4.1
    rwa [← hB, natDegree_map_eq_of_injective hφ] at this
  have h_sign_order_bounds : R.natDegree ≤ e := by
    have := natDegree_mul (primPart_ne_zero F) r_nonneg
    rw [← hR] at this
    omega
  have kappa_two_h_le_t_one_h : κ.natAbs ≤ H := by
    have hd : κ.natAbs ∣ F.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have hl : (F.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [← Int.abs_eq_natAbs]
      exact hFH _
    have h_last_bound : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 hF0)
    exact (Nat.le_of_dvd h_last_bound hd).trans (by exact_mod_cast hl)
  have h_kappa_exists : ((κ.natAbs : ℕ) : ℚ) = κ := by
    rw [Nat.cast_natAbs, abs_of_nonneg h_log_cubed_nonneg]
  have key : C (((κ.natAbs * b : ℕ)) : ℚ) * q = C (a : ℚ) * R.map φ := by
    rw [hR', ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [h_kappa_exists]
    field_simp
  have one_le_h : 1 ≤ H := by omega
  have hM1 : 1 ≤ 2 ^ e * (e + 1) * H := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ : height_bound_function_valuation_height_bounds_5 e H = 2 ^ e * (e + 1) * H * H * H := by
    simp only [height_bound_function_valuation_height_bounds_5]
    ring
  refine ⟨κ.natAbs * b, Nat.mul_pos (Int.natAbs_pos.2 h_nonneg_expression) corollary_Q, ?_, ?_, fun i => ?_⟩
  · rw [hQ]
    have h1 : κ.natAbs * b ≤ H * H := Nat.mul_le_mul kappa_two_h_le_t_one_h h_b_dvd_h
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hM1 (le_refl H)) (le_refl H)
    rw [one_mul] at h2
    exact h1.trans h2
  · rw [key]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_map_eq_of_injective hφ R).le.trans h_sign_order_bounds)
  · refine ⟨a * R.coeff i, ?_, ?_⟩
    · have h_ev_eq := factor_coefficient_bound (A := R) (B := F₀) hB0 (by rw [hR, mul_comm]) h_choice_2 b_lt_h i
      rw [abs_mul, Nat.abs_cast]
      have h_house_bound_3 : (a : ℤ) * ((2 ^ e * (e + 1) * H : ℕ) : ℤ) ≤ (height_bound_function_valuation_height_bounds_5 e H : ℤ) := by
        have hn : a * (2 ^ e * (e + 1) * H) ≤ height_bound_function_valuation_height_bounds_5 e H := by
          rw [hQ]
          calc a * (2 ^ e * (e + 1) * H) ≤ H * (2 ^ e * (e + 1) * H) := Nat.mul_le_mul_right _ hom_component_ne_zero
            _ = 2 ^ e * (e + 1) * H * H * 1 := by ring
            _ ≤ 2 ^ e * (e + 1) * H * H * H := Nat.mul_le_mul_left _ one_le_h
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left h_ev_eq (by positivity)).trans h_house_bound_3
    · rw [key, coeff_C_mul, coeff_map]
      simp [φ]

end valuation_height_bounds_4
