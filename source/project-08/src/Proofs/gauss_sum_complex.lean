module
public import Proofs.eisenstein_nonvanishing
public import Proofs.integral_taylor_coefficients

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds UpperHalfPlane Matrix CongruenceSubgroup Filter Topology Metric
open scoped MatrixGroups ModularForm
open integral_taylor_coefficients


private lemma integral_taylor_coefficients.has_integral_taylor_coefficients.congr {R : Subring ℂ} {f g : ℂ → ℂ} (h : has_integral_taylor_coefficients R f)
    (hfg : ∀ x, f x = g x) : has_integral_taylor_coefficients R g := by
  have : f = g := funext hfg
  exact this ▸ h

private noncomputable abbrev std_char_complex (p : ℕ) [Fact p.Prime] : ℂ :=
  (ZMod.stdAddChar (1 : ZMod p) : ℂ)

private lemma std_char_complex_in_set (p : ℕ) [Fact p.Prime] : std_char_complex p ∈ cyclotomic_subring p :=
  Subring.subset_closure (Set.mem_singleton _)

private lemma std_char_complex_norm_one (p : ℕ) [Fact p.Prime] : ‖std_char_complex p‖ = 1 := by
  rw [std_char_complex, ZMod.stdAddChar_apply]
  simp

private lemma std_char_complex_pow_p (p : ℕ) [Fact p.Prime] : std_char_complex p ^ p = 1 := by
  rw [std_char_complex, std_add_char_as_exp, ← Complex.exp_nat_mul]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private noncomputable def aux_complex_function (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (x : ℂ) : ℂ :=
  if a 0 = 0 then
    ((p : ℂ) ^ 12)⁻¹ * (euler_product_integral_taylor_coefficients (x ^ p) ^ (24 * p) * (euler_product_integral_taylor_coefficients (x ^ (p * p)) ^ 24)⁻¹)
  else std_char_complex p ^ ((a 1 / a 0).val * (p - 1)) * x ^ (p * p - 1) *
    euler_product_integral_taylor_coefficients (x ^ p) ^ (24 * p) *
      (euler_product_integral_taylor_coefficients (std_char_complex p ^ (a 1 / a 0).val * x) ^ 24)⁻¹

private lemma qparam_p_twelve_power_is_integral (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    has_integral_taylor_coefficients (cyclotomic_subring p) (fun x => (p : ℂ) ^ 12 * aux_complex_function p a x) := by
  set R := cyclotomic_subring p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hP := euler_product_power_subring R hp1
  have hP2 := euler_product_power_subring R (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)
  have h_has_fderiv_2 : ((p : ℂ) ^ 12) ∈ R := Subring.pow_mem _ (natCast_mem R p) _
  by_cases ha : a 0 = 0
  · have hinv := (hP2.1.pow 24).mem_inv_x (fun x hx => pow_ne_zero _ (hP2.2.1 x hx))
      (by simp [hP2.2.2])
    refine ((hP.1.pow (24 * p)).mul hinv).congr fun x => ?_
    simp only [aux_complex_function, ite_eq_left ha]
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  · set ζ := std_char_complex p
    set b := (a 1 / a 0).val
    have hζ : ζ ^ b ∈ R := Subring.pow_mem _ (std_char_complex_in_set p) _
    have hζ1 : ‖ζ ^ b‖ = 1 := by rw [norm_pow, std_char_complex_norm_one, one_pow]
    have hQ := euler_product_scaled_subring hζ hζ1
    have hinv := (hQ.1.pow 24).mem_inv_x (fun x hx => pow_ne_zero _ (hQ.2.1 x hx))
      (show euler_product_integral_taylor_coefficients (ζ ^ b * 0) ^ 24 = 1 by rw [hQ.2.2, one_pow])
    have hc : (p : ℂ) ^ 12 * ζ ^ (b * (p - 1)) ∈ R :=
      Subring.mul_mem _ h_has_fderiv_2 (Subring.pow_mem _ (std_char_complex_in_set p) _)
    refine ((((constant_has_integral_taylor hc).mul (monomial_has_subring_coefficients R (p * p - 1))).mul
      (hP.1.pow (24 * p))).mul hinv).congr fun x => ?_
    simp only [aux_complex_function, ite_eq_right ha]
    ring

private lemma qparam_p_has_sum_with_integral_coefficients (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : ℕ → ℂ, (∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m => c m * x ^ m) (aux_complex_function p a x)) ∧
      (∀ m, (p : ℂ) ^ 12 * c m ∈ cyclotomic_subring p) ∧
      c 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0 := by
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := qparam_p_twelve_power_is_integral p a
  refine ⟨fun m => ((p : ℂ) ^ 12)⁻¹ * taylor_coefficient_integral_taylor_coefficients (fun x => (p : ℂ) ^ 12 * aux_complex_function p a x) m,
    fun x hx => ?_, fun m => ?_, ?_⟩
  · have := (h.taylor_series_converges_integral_taylor_coefficients hx).mul_left ((p : ℂ) ^ 12)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
    simpa only [mul_assoc] using this
  · rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; exact h.2 m
  · simp only [taylor_coefficient_integral_taylor_coefficients, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, aux_complex_function]
    split_ifs with ha
    · simp [(euler_product_power_subring ⊥ (by omega : 1 ≤ p)).2.2,
        (euler_product_power_subring ⊥ (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)).2.2]
    · have : 4 ≤ p * p := by nlinarith
      have : p * p - 1 ≠ 0 := by omega
      simp [zero_pow this]

private lemma qparam_p_power_relation (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 (τ : ℂ) = Function.Periodic.qParam p (τ : ℂ) ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qparam_p_at_p_dot_tau (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 ((prime_as_positive_real p • τ : ℍ) : ℂ) =
      Function.Periodic.qParam p (τ : ℂ) ^ (p * p) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, prime_as_positive_real]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma qparam_p_at_b_dot_tau (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℕ) :
    Function.Periodic.qParam 1 ((inverse_prime_as_positive_real p • ((b : ℝ) +ᵥ τ) : ℍ) : ℂ) =
      std_char_complex p ^ b * Function.Periodic.qParam p (τ : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, std_char_complex, std_add_char_as_exp]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, inverse_prime_as_positive_real]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma discriminant_times_eisenstein_eq_qparam (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) :
    ModularForm.discriminant τ ^ (p - 1) * discriminant_ratio_valuation_height_bounds_5 τ a =
      aux_complex_function p a (Function.Periodic.qParam p (τ : ℂ)) := by
  set x := Function.Periodic.qParam p (τ : ℂ) with hx
  have hx0 : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxn : ‖x‖ < 1 := Function.Periodic.norm_qParam_lt_one
    (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hΔ := discriminant_in_terms_of_euler_product τ
  rw [qparam_p_power_relation p τ] at hΔ
  have fourier_parity := (euler_product_power_subring ⊥ (by omega : 1 ≤ p)).2.1 x hxn
  unfold discriminant_ratio_valuation_height_bounds_5 aux_complex_function
  split_ifs with ha
  · have h_aeval_eq_eval := discriminant_in_terms_of_euler_product (prime_as_positive_real p • τ)
    rw [qparam_p_at_p_dot_tau p τ] at h_aeval_eq_eval
    have implies_euclidean_plane := (euler_product_power_subring ⊥ (by nlinarith : 1 ≤ p * p)).2.1 x hxn
    rw [hΔ, h_aeval_eq_eval, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul x p p, pow_mul (euler_product_integral_taylor_coefficients (x ^ p)) 24 p, ← pow_mul x p p]
    have hy : (x ^ p) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx0)
    field_simp
  · set b := (a 1 / a 0).val
    have iterate_sum_bound := discriminant_in_terms_of_euler_product (inverse_prime_as_positive_real p • ((b : ℝ) +ᵥ τ))
    rw [qparam_p_at_b_dot_tau p τ b] at iterate_sum_bound
    have hζ1 : ‖std_char_complex p ^ b‖ = 1 := by rw [norm_pow, std_char_complex_norm_one, one_pow]
    have lie_adj_intertwining := (euler_product_scaled_subring (R := ⊤) (Subring.mem_top _) hζ1).2.1 x hxn
    have zeta_nonneg : std_char_complex p ^ b ≠ 0 := by
      intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    rw [hΔ, iterate_sum_bound, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul (euler_product_integral_taylor_coefficients (x ^ p)) 24 p]
    have hw : std_char_complex p ^ b * std_char_complex p ^ (b * (p - 1)) = 1 := by
      have hb : b + b * (p - 1) = p * b := by zify [hp1]; ring
      rw [← pow_add, hb, pow_mul, std_char_complex_pow_p, one_pow]
    have hX : x * x ^ (p * p - 1) = (x ^ p) ^ p := by
      rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel (by nlinarith)]
    rw [← hX]
    field_simp
    rw [hw]

private lemma discriminant_sl2_transformation_valuation_height_bounds_5 (M : SL(2, ℤ)) {w z : ℍ}
    (h : (w : ℂ) * ((M 1 0 : ℂ) * z + M 1 1) = (M 0 0 : ℂ) * z + M 0 1) :
    ModularForm.discriminant w = ((M 1 0 : ℂ) * z + M 1 1) ^ 12 * ModularForm.discriminant z := by
  have hd : ((M 1 0 : ℂ) * z + M 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (M : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  have hw : w = M • z := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, eq_div_iff (by simpa using hd)]
    simpa using h
  have hinv : (⇑CuspForm.discriminant ∣[(12 : ℤ)] M) = ⇑CuspForm.discriminant :=
    SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨M, rfl⟩
  have hz := congr_fun hinv z
  rw [ModularForm.SL_slash_apply] at hz
  simp only [CuspForm.coe_discriminant] at hz
  rw [hw]
  have hd' : UpperHalfPlane.denom (M : GL (Fin 2) ℝ) z = (M 1 0 : ℂ) * z + M 1 1 := by
    simp [UpperHalfPlane.denom]
  rw [hd', _root_.zpow_neg, zpow_ofNat] at hz
  rw [← hz]
  field_simp

private lemma discriminant_translation_invariant_valuation_height_bounds_5_5 {w z : ℍ} (t : ℤ) (h : (w : ℂ) = z + t) :
    ModularForm.discriminant w = ModularForm.discriminant z := by
  have := discriminant_sl2_transformation_valuation_height_bounds_5 (⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ))
    (w := w) (z := z) (by simp [h])
  simpa using this

private lemma p_dot_tau_coeq (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    ((prime_as_positive_real p • τ : ℍ) : ℂ) = p * τ := by
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp [prime_as_positive_real, Complex.real_smul]

private lemma b_dot_tau_over_p_coeq (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℝ) :
    ((inverse_prime_as_positive_real p • (b +ᵥ τ) : ℍ) : ℂ) = (b + τ) / p := by
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
  simp [inverse_prime_as_positive_real, Complex.real_smul, div_eq_inv_mul]
  ring

private noncomputable def row_add_scaled (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ (p - 1) * discriminant_ratio_valuation_height_bounds_5 τ a

private lemma modular_form_p_a_T_equivariance (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    row_add_scaled p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.T =
      row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1) := by
  have boolean_component_weight : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1 =
      ![a 0, a 0 + a 1] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_T]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  funext τ
  rw [ModularForm.SL_slash_apply, boolean_component_weight]
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [hd, _root_.one_zpow, mul_one, UpperHalfPlane.modular_T_smul]
  have h1 : ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ :=
    discriminant_translation_invariant_valuation_height_bounds_5_5 1 (by simp [UpperHalfPlane.coe_vadd]; ring)
  by_cases ha : a 0 = 0
  · simp only [row_add_scaled, discriminant_ratio_valuation_height_bounds_5, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_true]
    rw [discriminant_translation_invariant_valuation_height_bounds_5_5 (w := prime_as_positive_real p • ((1 : ℝ) +ᵥ τ)) (z := prime_as_positive_real p • τ) p
      (by simp only [p_dot_tau_coeq, UpperHalfPlane.coe_vadd]; push_cast; ring)]
  · simp only [row_add_scaled, discriminant_ratio_valuation_height_bounds_5, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_false]
    set b := (a 1 / a 0).val
    set b' := ((a 0 + a 1) / a 0).val
    have hb : ((b + 1 : ℕ) : ZMod p) = (b' : ZMod p) := by
      simp only [b, b', ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hdvd : (p : ℤ) ∣ ((b + 1 : ℕ) : ℤ) - (b' : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at hb ⊢
      rw [hb, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    rw [discriminant_translation_invariant_valuation_height_bounds_5_5 (w := inverse_prime_as_positive_real p • ((b : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ)))
      (z := inverse_prime_as_positive_real p • ((b' : ℝ) +ᵥ τ)) t (by
        simp only [b_dot_tau_over_p_coeq, UpperHalfPlane.coe_vadd]
        have ht' : ((b : ℂ) + 1) - b' = p * t := by exact_mod_cast ht
        field_simp
        push_cast
        linear_combination ht')]

private lemma tau_power_cancellation {p : ℕ} {τ D X Y : ℂ} (hτ : τ ≠ 0) (hY : Y ≠ 0)
    (hX : X = τ ^ 12 * Y) :
    (τ ^ 12 * D) ^ (p - 1) * (τ ^ 12 * D / X) * τ ^ (-((12 * (p - 1) : ℕ) : ℤ)) =
      D ^ (p - 1) * (D / Y) := by
  subst hX
  rw [_root_.zpow_neg, zpow_natCast, mul_pow, pow_mul]
  field_simp

private lemma modular_form_p_a_S_equivariance (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (ha0 : a ≠ 0) :
    row_add_scaled p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.S =
      row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1) := by
  have boolean_component_weight : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1 =
      ![a 1, -a 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_S]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [ModularForm.SL_slash_apply, boolean_component_weight]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) τ = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have h_deg_le_s : ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 *
      ModularForm.discriminant τ := by
    have := discriminant_sl2_transformation_valuation_height_bounds_5 ModularGroup.S (w := ModularGroup.S • τ) (z := τ)
      (by rw [hs]; simp [ModularGroup.coe_S]; field_simp)
    simpa [ModularGroup.coe_S] using this
  rw [hd]
  simp only [row_add_scaled, discriminant_ratio_valuation_height_bounds_5, h_deg_le_s, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a 0 = 0
  · have imaginary_part_inequality : a 1 ≠ 0 := by
      intro h; apply ha0; ext i; fin_cases i <;> simp [ha, h]
    simp only [ha, imaginary_part_inequality, ite_true, ite_false, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero]
    refine tau_power_cancellation hτ (ModularForm.discriminant_ne_zero _) ?_
    set z := inverse_prime_as_positive_real p • ((0 : ℝ) +ᵥ τ)
    have hz : (z : ℂ) = τ / p := by rw [b_dot_tau_over_p_coeq]; simp
    have := discriminant_sl2_transformation_valuation_height_bounds_5 ModularGroup.S (w := prime_as_positive_real p • ModularGroup.S • τ) (z := z)
      (by rw [p_dot_tau_coeq, hs, hz]; simp [ModularGroup.coe_S]; field_simp)
    simp only [ModularGroup.coe_S] at this
    rw [this]
    simp [hz]
    field_simp
  · simp only [ha, ite_false]
    by_cases imaginary_part_inequality : a 1 = 0
    · simp only [imaginary_part_inequality, ite_true, zero_div, ZMod.val_zero, Nat.cast_zero]
      refine tau_power_cancellation hτ (mul_ne_zero (pow_ne_zero _ hp)
        (ModularForm.discriminant_ne_zero _)) ?_
      have := discriminant_sl2_transformation_valuation_height_bounds_5 ModularGroup.S
        (w := inverse_prime_as_positive_real p • ((0 : ℝ) +ᵥ ModularGroup.S • τ)) (z := prime_as_positive_real p • τ)
        (by
          rw [b_dot_tau_over_p_coeq, p_dot_tau_coeq, hs]; simp [ModularGroup.coe_S]
          field_simp)
      simp only [ModularGroup.coe_S] at this
      rw [this]
      rw [p_dot_tau_coeq]
      simp
      ring
    · simp only [imaginary_part_inequality, ite_false]
      set b := (a 1 / a 0).val
      set b' := (-a 0 / a 1).val
      have hb : ((b * b' + 1 : ℕ) : ZMod p) = 0 := by
        simp only [b, b', Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
          Nat.cast_one]
        field_simp
        ring
      obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hb
      have hM : ((b : ℤ) * -(b' : ℤ)) - (-(t : ℤ)) * p = 1 := by
        have : ((b * b' + 1 : ℕ) : ℤ) = p * t := by exact_mod_cast ht
        push_cast at this
        linarith
      let M : SL(2, ℤ) := ⟨!![(b : ℤ), -(t : ℤ); (p : ℤ), -(b' : ℤ)], by
        simp [Matrix.det_fin_two]; linarith⟩
      refine tau_power_cancellation hτ (ModularForm.discriminant_ne_zero _) ?_
      have hz : ((inverse_prime_as_positive_real p • ((b' : ℝ) +ᵥ τ) : ℍ) : ℂ) = (b' + τ) / p := by
        rw [b_dot_tau_over_p_coeq]; push_cast; ring
      have ht' : (b : ℂ) * b' + 1 = p * t := by exact_mod_cast ht
      have := discriminant_sl2_transformation_valuation_height_bounds_5 M (w := inverse_prime_as_positive_real p • ((b : ℝ) +ᵥ ModularGroup.S • τ))
        (z := inverse_prime_as_positive_real p • ((b' : ℝ) +ᵥ τ))
        (by
          rw [b_dot_tau_over_p_coeq, hs, hz]
          simp [M]
          field_simp
          linear_combination (-(τ : ℂ)) * ht')
      rw [this]
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_natCast, hz, Int.cast_neg, mul_eq_mul_right_iff, M]
      left
      field_simp
      ring

private lemma sl2_zmod_mul_coeq {p : ℕ} (g h : SL(2, ZMod p)) : (g * h).1 = g.1 * h.1 := rfl

private lemma sl2_zmod_one_coeq {p : ℕ} : (1 : SL(2, ZMod p)).1 = 1 := rfl

private lemma sl2_map_preserves_nonzero (p : ℕ) [Fact p.Prime] {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (γ : SL(2, ℤ)) : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 ≠ 0 := by
  intro h
  apply ha
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  have : a = (a ᵥ* g.1) ᵥ* (g⁻¹).1 := by
    rw [Matrix.vecMul_vecMul, ← sl2_zmod_mul_coeq, mul_inv_cancel, sl2_zmod_one_coeq, Matrix.vecMul_one]
  rw [this, h, Matrix.zero_vecMul]

private def slash_action_subgroup (p : ℕ) [Fact p.Prime] : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ a : Fin 2 → ZMod p, a ≠ 0 →
    row_add_scaled p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
      row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)}
  one_mem' := fun a _ => by simp
  mul_mem' := by
    intro γ δ hγ hδ a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [SlashAction.slash_mul, hγ a ha, hδ _ (sl2_map_preserves_nonzero p ha γ), map_mul,
      sl2_zmod_mul_coeq, Matrix.vecMul_vecMul]
  inv_mem' := by
    intro γ hγ a ha
    simp only [Set.mem_ofPred_eq] at *
    set a' := a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹).1
    have ha' : a' ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 = a := by
      rw [Matrix.vecMul_vecMul, ← sl2_zmod_mul_coeq, ← map_mul, inv_mul_cancel, map_one, sl2_zmod_one_coeq,
        Matrix.vecMul_one]
    have h := hγ a' (sl2_map_preserves_nonzero p ha _)
    rw [ha'] at h
    rw [← h, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma slash_action_subgroup_is_top (p : ℕ) [Fact p.Prime] : slash_action_subgroup p = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · exact fun a ha => modular_form_p_a_S_equivariance p a ha
  · exact fun a _ => modular_form_p_a_T_equivariance p a

theorem eisenstein_implication_main : eisenstein_implication := by
  intro h_intro_82 p _ p_ge_five
  have exp_nilpotent_intertiner := fun a => qparam_p_has_sum_with_integral_coefficients p a
  choose c c_witness h_nonunit_lt_one hc0 using exp_nilpotent_intertiner
  have dg_deg_bot_eq : ∀ (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)), a ≠ 0 →
      row_add_scaled p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
        row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) :=
    fun a γ ha => (slash_action_subgroup_is_top p ▸ Subgroup.mem_top γ : γ ∈ slash_action_subgroup p) a ha
  have group_convolution_form : ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      a ≠ 0 → ⇑g = row_add_scaled p a ∧ qExpansion p g = PowerSeries.mk (c a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    have hsum : ∀ (γ : SL(2, ℤ)) (τ : ℍ), HasSum (fun m =>
        c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) m *
          Function.Periodic.qParam (p : ℕ) τ ^ m)
        (row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) := by
      intro γ τ
      rw [row_add_scaled, discriminant_times_eisenstein_eq_qparam]
      exact c_witness _ _ (Function.Periodic.norm_qParam_lt_one
        (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos))
    have h_discriminant_div : ∀ γ δ : SL(2, ℤ),
        row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) ∣[
          ((12 * (p - 1) : ℕ) : ℤ)] δ =
        row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (γ * δ)).1) := by
      intro γ δ
      rw [dg_deg_bot_eq _ _ (sl2_map_preserves_nonzero p ha γ), map_mul, sl2_zmod_mul_coeq, Matrix.vecMul_vecMul]
    have h_snd_eq_zero : ∀ γ ∈ CongruenceSubgroup.Gamma p,
        row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) =
        row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) 1).1) := by
      intro γ hγ
      have h1 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 :=
        CongruenceSubgroup.Gamma_mem'.mp hγ
      rw [h1, map_one]
    obtain ⟨g, hg1, hg2⟩ := h_intro_82 p ((12 * (p - 1) : ℕ) : ℤ)
      (fun γ => row_add_scaled p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (fun γ => c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (Fact.out : p.Prime).one_lt.le hsum h_discriminant_div h_snd_eq_zero
    refine ⟨g, fun _ => ⟨by simpa [sl2_zmod_one_coeq] using hg1, ?_⟩⟩
    have := (hg2 1).2
    simpa [sl2_zmod_one_coeq] using this
  choose e he using group_convolution_form
  refine ⟨e, fun a τ ha => ?_, fun a γ ha => ?_, fun a i ha => ?_, fun a ha => ?_⟩
  · rw [(he a ha).1]; rfl
  · rw [(he a ha).1, (he _ (sl2_map_preserves_nonzero p ha γ)).1]
    exact dg_deg_bot_eq a γ ha
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact h_nonunit_lt_one a i
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact hc0 a

end valuation_height_bounds_4
