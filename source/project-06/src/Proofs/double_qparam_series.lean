module

public import Proofs.fourier_modular_norm

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

private noncomputable def double_qparam_char_term (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def double_log_expansion_term (c : cocycle_type p) (ψ : subgroup_type p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (cocycle_eval c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - double_qparam_char_term x z₁ z₂)

private noncomputable def single_qparam_char_term (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  ZMod.stdAddChar x.2 * qParam p z ^ (x.1 + 1)

private noncomputable def single_log_expansion_term (c : cocycle_type p) (ψ : subgroup_type p) (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  (c ψ 0 (matrix_entry_valuation_height_bounds_5 (x.1 + 1 : ℕ) x.2 0) : ℂ) * Complex.log (1 - single_qparam_char_term x z)

private noncomputable def triple_euler_product (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p z₂ ^ d - ZMod.stdAddChar b * qParam p z₁ ^ a) ^ (cocycle_eval c ψ a b d).toNat

private theorem double_log_series_identity (τ₁ τ₂ : ℍ) :
    log_series_term c ψ τ₁ τ₂ = ∑' x, double_log_expansion_term c ψ x τ₁ τ₂ := rfl

private theorem single_log_series_identity (τ : ℍ) : single_log_series 0 c ψ τ = ∑' x, single_log_expansion_term c ψ x τ := rfl

private theorem valuation_nonneg_valuation_height_bounds_5 (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ZMod p) : 0 ≤ cocycle_eval c ψ a b d := by
  obtain ⟨-, -, -, ideal_restriction_norm_bound, hcong, -, every_mv_polynomial_is_bounded, -⟩ := H.2.2 ψ hψ
  unfold cocycle_eval
  have hm : -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) := by push_cast; ring
  rw [hm]
  by_cases hle : a * d ≤ m₀
  · by_cases hc : ((a * d : ℕ) : ZMod p) = (matrix_entry_valuation_height_bounds_5 (p := p) a b d).det
    · have h := (every_mv_polynomial_is_bounded (a * d) (matrix_entry_valuation_height_bounds_5 a b d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ wt t.1 t.2 ψ (matrix_entry_valuation_height_bounds_5 (p := p) (a : ℤ) b (d : ℤ)) (a * d : ℕ) := by
        unfold wt; positivity
      have h0 : (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (matrix_entry_valuation_height_bounds_5 a b d) : ℝ) :=
        le_trans (by positivity) h
      exact_mod_cast h0
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [ideal_restriction_norm_bound _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]

private theorem coefficient_triple_product_identity (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (τ₁ τ₂ : ℍ) :
    triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ = triple_euler_product c ψ m₀ τ₁ τ₂ := by
  unfold triple_product_valuation_height_bounds_5 triple_euler_product
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d hd =>
    Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.mem_Icc] at ha hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (valuation_nonneg_valuation_height_bounds_5 H hψ ha.1 hd.1 b)
  rw [hn, zpow_natCast, Int.toNat_natCast]

private theorem coefficient_exponential_growth_bound (H : good_coefficient_system t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (m : ℤ) (X : mat2_zmod_p p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.fourier_coefficient_subexponential_bound
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem sqrt_am_gm_inequality {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have block_sign_matrix : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs block_sign_matrix]

private theorem exp_negative_less_than_one {Y : ℝ} (hY : 0 < Y) : exp (-π * Y / p) < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
  have : 0 < π * Y / p := by positivity
  linarith [show -π * Y / p = -(π * Y / p) by ring]

private theorem qparam_norm_bound_valuation_height_bounds_5_2 {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ‖qParam p z‖ ≤ exp (-π * Y / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_qParam]
  apply Real.exp_le_exp.mpr
  have h : π * Y / p ≤ 2 * π * z.im / p :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hp.le
  linarith [show -2 * π * z.im / p = -(2 * π * z.im / p) by ring,
    show -π * Y / p = -(π * Y / p) by ring]

private theorem log_one_minus_y_norm_bound {y : ℂ} {r : ℝ} (hy : ‖y‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1 - y)‖ ≤ (1 - r)⁻¹ * ‖y‖ := by
  have hy1 : ‖-y‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hy1
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have hu0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hu1 : ‖y‖ < 1 := lt_of_le_of_lt hy hr
  have boolean_component_weight : (1 - ‖y‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have cons_le_sum_pairs : 0 ≤ (1 - ‖y‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have key : ‖y‖ * ((1 - ‖y‖) * (1 - ‖y‖)⁻¹) = ‖y‖ := by
    rw [mul_inv_cancel₀ (by linarith), mul_one]
  calc ‖y‖ ^ 2 * (1 - ‖y‖)⁻¹ / 2 + ‖y‖ ≤ (1 - ‖y‖)⁻¹ * ‖y‖ := by
        nlinarith [mul_nonneg (mul_nonneg hu0 hu0) cons_le_sum_pairs]
    _ ≤ (1 - r)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right boolean_component_weight hu0

private theorem double_index_summability {ρ₁ ρ₂ : ℝ} (h_mul_le_max : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (h_mul_le_max_2 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => M * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_mul_le_max h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_mul_le_max_2 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem single_index_summability {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p => M * (ρ ^ (x.1 + 1) * 1) := by
  have g₁ : Summable fun i : ℕ => ρ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ ^ (i + 1)) (g := fun _ : ZMod p => (1 : ℝ))
    g₁ Summable.of_finite (fun i => by positivity) (fun _ => zero_le_one)).mul_left _

private theorem two_var_coefficient_bound_via_rho {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : mat2_zmod_p p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (h_psi_prop_4 : ρ₁ ≤ 1) (rho_two_exists : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖double_qparam_char_term x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖double_log_expansion_term c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have rho_pos_3 : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have h_rho2_nonneg : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have pair_fst_arg : ‖double_qparam_char_term (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [double_qparam_char_term, ZMod.stdAddChar_apply]
  have h_j_bound_2 : ‖double_qparam_char_term (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [pair_fst_arg]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one rho_pos_3 h_psi_prop_4 (by omega))
          (pow_le_of_le_one h_rho2_nonneg rho_two_exists (by omega)) (by positivity) rho_pos_3
      _ ≤ 1 / 2 := hρ
  refine ⟨h_j_bound_2, ?_⟩
  have nonvanishing_log_representation : ‖Complex.log (1 - double_qparam_char_term (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -double_qparam_char_term (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, pair_fst_arg] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := sqrt_am_gm_inequality (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have h_deg : ‖(cocycle_eval c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
    rw [Complex.norm_intCast]
    refine (hc _ _).trans ?_
    calc C * exp (K * √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ))) ≤
          C * exp (K * (s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  calc ‖double_log_expansion_term c ψ (i, b, j) z₁ z₂‖ =
        ‖(cocycle_eval c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - double_qparam_char_term (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul h_deg nonvanishing_log_representation (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem two_var_coefficient_bound_via_imaginary {C K Y₁ Y₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : mat2_zmod_p p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (pos_def_preserved : 0 < Y₁) (h_map_im_eq : 0 < Y₂) (hY : (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) ≤ Y₁ * Y₂)
    {z₁ z₂ : ℂ} (h₁ : Y₁ < z₁.im) (h₂ : Y₂ < z₂.im) (x : ℕ × ZMod p × ℕ) :
    ‖double_qparam_char_term x z₁ z₂‖ ≤ 1 / 2 ∧ ‖double_log_expansion_term c ψ x z₁ z₂‖ ≤
      3 / 2 * C * (exp (-π * Y₁ / p) ^ (x.1 + 1) * (1 * exp (-π * Y₂ / p) ^ (x.2.2 + 1))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < π / p := by positivity
  have hy₁ : 0 < z₁.im := pos_def_preserved.trans h₁
  have hy₂ : 0 < z₂.im := h_map_im_eq.trans h₂
  set l : ℝ := π / (p * (K + 1)) with hl
  have k_log_pos : K * l ≤ π / p := by
    have e : K * l = K / (K + 1) * (π / p) := by rw [hl]; field_simp
    rw [e]
    exact mul_le_of_le_one_left ha.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have exp_nilpotent_intertiner : ∀ {Y y : ℝ}, 0 < y → Y < y →
      exp (K * (l * y)) * exp (-2 * π * y / p) ≤ exp (-π * Y / p) := by
    intro Y y hy h_compat_bounded
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : -2 * π * y / p = -2 * (π / p) * y := by ring
    have e2 : -π * Y / p = -(π / p) * Y := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right k_log_pos hy.le, mul_lt_mul_of_pos_left h_compat_bounded ha]
  have hs : 1 ≤ 4 * (l * z₁.im) * (l * z₂.im) := by
    have h_eval_pair : Y₁ * Y₂ < z₁.im * z₂.im := mul_lt_mul'' h₁ h₂ pos_def_preserved.le h_map_im_eq.le
    have e : 4 * (l * z₁.im) * (l * z₂.im) =
        z₁.im * z₂.im / ((p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2)) := by
      rw [hl]; field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    linarith
  have hsum : p / π ≤ Y₁ + Y₂ := by
    have h1 : (p / π) ^ 2 / 4 ≤ Y₁ * Y₂ := by
      refine le_trans ?_ hY
      rw [show ((p : ℝ) / π) ^ 2 / 4 = p ^ 2 * 1 / (4 * π ^ 2) by ring]
      gcongr
      exact one_le_pow₀ (by linarith)
    have h2 : (p / π) ^ 2 ≤ (Y₁ + Y₂) ^ 2 := by nlinarith [sq_nonneg (Y₁ - Y₂)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hρ : exp (-π * Y₁ / p) * exp (-π * Y₂ / p) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_neg_one_lt_half.le
    have h3 : 1 ≤ π / p * (Y₁ + Y₂) := by
      calc (1 : ℝ) = π / p * (p / π) := by field_simp
        _ ≤ π / p * (Y₁ + Y₂) := by gcongr
    linarith [show -π * Y₁ / p + -π * Y₂ / p = -(π / p * (Y₁ + Y₂)) by ring]
  exact two_var_coefficient_bound_via_rho hC hK hc (by positivity) (by positivity) hs
    (by rw [norm_qParam]; exact exp_nilpotent_intertiner hy₁ h₁) (by rw [norm_qParam]; exact exp_nilpotent_intertiner hy₂ h₂)
    (exp_negative_less_than_one pos_def_preserved).le (exp_negative_less_than_one h_map_im_eq).le hρ x

private theorem one_var_coefficient_bound {C K ρ : ℝ}
    (hc : ∀ (m : ℤ) (X : mat2_zmod_p p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ))) {z : ℂ}
    (hq : ‖qParam p z‖ ≤ ρ) (hρ : ρ < 1) (x : ℕ × ZMod p) :
    ‖single_qparam_char_term x z‖ ≤ ρ ∧ ‖single_log_expansion_term c ψ x z‖ ≤ C * (1 - ρ)⁻¹ * (ρ ^ (x.1 + 1) * 1) := by
  obtain ⟨i, b⟩ := x
  have h_delta_bound_4 : 0 ≤ ρ := (norm_nonneg _).trans hq
  have pair_fst_arg : ‖single_qparam_char_term (i, b) z‖ = ‖qParam p z‖ ^ (i + 1) := by
    simp [single_qparam_char_term, ZMod.stdAddChar_apply]
  have house_pow_le_pow_house : ‖qParam p z‖ ^ (i + 1) ≤ ρ ^ (i + 1) := by gcongr
  have h_j_bound_2 : ‖single_qparam_char_term (i, b) z‖ ≤ ρ := by
    rw [pair_fst_arg]
    exact house_pow_le_pow_house.trans (pow_le_of_le_one h_delta_bound_4 hρ.le (by omega))
  refine ⟨h_j_bound_2, ?_⟩
  have nonvanishing_log_representation := log_one_minus_y_norm_bound h_j_bound_2 hρ
  rw [pair_fst_arg] at nonvanishing_log_representation
  have h_deg : ‖(c ψ 0 (matrix_entry_valuation_height_bounds_5 (i + 1 : ℕ) b 0) : ℂ)‖ ≤ C := by
    rw [Complex.norm_intCast]
    simpa using hc 0 (matrix_entry_valuation_height_bounds_5 (i + 1 : ℕ) b 0)
  have valuation_compat_3 : 0 ≤ C := (norm_nonneg _).trans h_deg
  have boolean_component_weight : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖single_log_expansion_term c ψ (i, b) z‖ = ‖(c ψ 0 (matrix_entry_valuation_height_bounds_5 (i + 1 : ℕ) b 0) : ℂ)‖ *
        ‖Complex.log (1 - single_qparam_char_term (i, b) z)‖ := norm_mul _ _
    _ ≤ C * ((1 - ρ)⁻¹ * ‖qParam p z‖ ^ (i + 1)) :=
        mul_le_mul h_deg nonvanishing_log_representation (norm_nonneg _) valuation_compat_3
    _ ≤ C * ((1 - ρ)⁻¹ * ρ ^ (i + 1)) := by gcongr
    _ = C * (1 - ρ)⁻¹ * (ρ ^ (i + 1) * 1) := by ring

private theorem one_minus_unit_in_slit_plane {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem two_var_series_diff_first_var (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖double_qparam_char_term x z w‖ < 1) : DifferentiableAt ℂ (fun z => double_log_expansion_term c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => double_qparam_char_term x z w) z := by
    unfold double_qparam_char_term; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (one_minus_unit_in_slit_plane h))

private theorem two_var_series_diff_second_var (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖double_qparam_char_term x w z‖ < 1) : DifferentiableAt ℂ (fun z => double_log_expansion_term c ψ x w z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => double_qparam_char_term x w z) z := by
    unfold double_qparam_char_term; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (one_minus_unit_in_slit_plane h))

private theorem one_var_series_diff (x : ℕ × ZMod p) {z : ℂ} (h : ‖single_qparam_char_term x z‖ < 1) :
    DifferentiableAt ℂ (fun z => single_log_expansion_term c ψ x z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => single_qparam_char_term x z) z := by
    unfold single_qparam_char_term; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (one_minus_unit_in_slit_plane h))

private theorem two_var_series_continuous (x : ℕ × ZMod p × ℕ) {w : ℂ × ℂ}
    (h : ‖double_qparam_char_term x w.1 w.2‖ < 1) :
    ContinuousAt (fun w : ℂ × ℂ => double_log_expansion_term c ψ x w.1 w.2) w := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have hd : ContinuousAt (fun w : ℂ × ℂ => double_qparam_char_term x w.1 w.2) w := by
    unfold double_qparam_char_term; fun_prop
  exact continuousAt_const.mul ((continuousAt_const.sub hd).clog (one_minus_unit_in_slit_plane h))

private theorem fixed_m_series_diff_first_var (w : ℂ) :
    Differentiable ℂ fun z => triple_euler_product c ψ m₀ z w := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold triple_euler_product; fun_prop

private theorem fixed_m_series_diff_second_var (w : ℂ) :
    Differentiable ℂ fun z => triple_euler_product c ψ m₀ w z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold triple_euler_product; fun_prop

private theorem fixed_m_series_continuous : Continuous fun w : ℂ × ℂ => triple_euler_product c ψ m₀ w.1 w.2 := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  unfold triple_euler_product; fun_prop

private theorem upper_half_plane_coeq_complex {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos (hY.trans_lt hz)]

theorem good_coefficient_system.theta_series_diff_on_region (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) :
    ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => eisenstein_series_factor c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := coefficient_exponential_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with submatrix_def
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have opaque_X_property_from_group_data : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have pos_def_preserved : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_norm_bound_20 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    two_var_coefficient_bound_via_imaginary (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) pos_def_preserved (half_pos hy) hY (opaque_X_property_from_group_data z hz)
      (half_lt_self hy) x
  have hq : ∀ z ∈ U, ‖qParam p z‖ ≤ exp (-π * (2 * D / τ₂.im) / p) := fun z hz =>
    qparam_norm_bound_valuation_height_bounds_5_2 pos_def_preserved.le (opaque_X_property_from_group_data z hz)
  have hρ := exp_negative_less_than_one (p := p) pos_def_preserved
  have ideal_restriction_norm_bound : DifferentiableOn ℂ (fun z => ∑' x, double_log_expansion_term c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (double_index_summability (by positivity) hρ (by positivity) (exp_negative_less_than_one (half_pos hy))
        (3 / 2 * C))
      (fun x z hz => (two_var_series_diff_first_var x
        (((h_norm_bound_20 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_norm_bound_20 x z hz).2)
  have hunit : DifferentiableOn ℂ (fun z => ∑' x, single_log_expansion_term c ψ x z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (single_index_summability (by positivity) hρ (C * (1 - exp (-π * (2 * D / τ₂.im) / p))⁻¹))
      (fun x z hz => (one_var_series_diff x
        (((one_var_coefficient_bound (hc ψ hψ) (hq z hz) hρ x).1).trans_lt hρ)).differentiableWithinAt)
      hU (fun x z hz => (one_var_coefficient_bound (hc ψ hψ) (hq z hz) hρ x).2)
  have log_bound : DifferentiableOn ℂ (fun z => qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀) *
      triple_euler_product c ψ m₀ z τ₂ * Complex.exp ((∑' x, double_log_expansion_term c ψ x z τ₂) + ∑' x, single_log_expansion_term c ψ x z))
      U :=
    ((differentiableOn_const _).mul (fixed_m_series_diff_first_var _).differentiableOn).mul
      (ideal_restriction_norm_bound.add hunit).cexp
  refine log_bound.congr fun z hz => ?_
  simp only [eisenstein_series_factor, coefficient_triple_product_identity H hψ, double_log_series_identity, single_log_series_identity,
    upper_half_plane_coeq_complex pos_def_preserved.le (opaque_X_property_from_group_data z hz)]

theorem good_coefficient_system.theta_series_alt_diff_on_region (H : good_coefficient_system t N₀ m₀ c F)
    (hψ : ψ.submodule_predicate_via_naturals t) : ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => main_expression_two_var c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := coefficient_exponential_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with submatrix_def
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have opaque_X_property_from_group_data : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have pos_def_preserved : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_norm_bound_20 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    two_var_coefficient_bound_via_imaginary (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) pos_def_preserved (half_pos hy) hY (opaque_X_property_from_group_data z hz)
      (half_lt_self hy) x
  have ideal_restriction_norm_bound : DifferentiableOn ℂ (fun z => ∑' x, double_log_expansion_term c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (double_index_summability (by positivity) (exp_negative_less_than_one pos_def_preserved) (by positivity)
        (exp_negative_less_than_one (half_pos hy)) (3 / 2 * C))
      (fun x z hz => (two_var_series_diff_first_var x
        (((h_norm_bound_20 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_norm_bound_20 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have log_bound : DifferentiableOn ℂ (fun z => qParam p z ^ (-weighted_cocycle_sum 0 c ψ m₀) *
      qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀) * triple_euler_product c ψ m₀ z τ₂ *
        Complex.exp (∑' x, double_log_expansion_term c ψ x z τ₂)) U :=
    (((hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn.mul
      (differentiableOn_const _)).mul (fixed_m_series_diff_first_var _).differentiableOn).mul
      ideal_restriction_norm_bound.cexp
  refine log_bound.congr fun z hz => ?_
  simp only [main_expression_two_var, coefficient_triple_product_identity H hψ, double_log_series_identity, upper_half_plane_coeq_complex pos_def_preserved.le (opaque_X_property_from_group_data z hz)]

theorem good_coefficient_system.theta_series_alt_diff_in_tau (H : good_coefficient_system t N₀ m₀ c F)
    (hψ : ψ.submodule_predicate_via_naturals t) : ∃ C : ℝ, ∀ τ₁ : ℍ,
      DifferentiableOn ℂ (fun z => main_expression_two_var c ψ m₀ τ₁ (ofComplex z)) {z | C < τ₁.im * z.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := coefficient_exponential_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₁ => ?_⟩
  have hy := τ₁.im_pos
  set U : Set ℂ := {z | 2 * D < τ₁.im * z.im} with submatrix_def
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have opaque_X_property_from_group_data : ∀ z ∈ U, 2 * D / τ₁.im < z.im := fun z hz => by
    have h : 2 * D < τ₁.im * z.im := hz
    rw [div_lt_iff₀ hy]; linarith [mul_comm τ₁.im z.im]
  have h_map_im_eq : 0 < 2 * D / τ₁.im := by positivity
  have hY : D ≤ τ₁.im / 2 * (2 * D / τ₁.im) := le_of_eq (by field_simp)
  have h_norm_bound_20 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    two_var_coefficient_bound_via_imaginary (z₁ := (τ₁ : ℂ)) hC hK (hc ψ hψ) (half_pos hy) h_map_im_eq hY
      (half_lt_self hy) (opaque_X_property_from_group_data z hz) x
  have ideal_restriction_norm_bound : DifferentiableOn ℂ (fun z => ∑' x, double_log_expansion_term c ψ x τ₁ z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (double_index_summability (by positivity) (exp_negative_less_than_one (half_pos hy)) (by positivity)
        (exp_negative_less_than_one h_map_im_eq) (3 / 2 * C))
      (fun x z hz => (two_var_series_diff_second_var x
        (((h_norm_bound_20 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_norm_bound_20 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have log_bound : DifferentiableOn ℂ (fun z => qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) *
      qParam p z ^ (-weighted_cocycle_sum 1 c ψ m₀) * triple_euler_product c ψ m₀ τ₁ z *
        Complex.exp (∑' x, double_log_expansion_term c ψ x τ₁ z)) U :=
    (((differentiableOn_const _).mul
      (hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn).mul
      (fixed_m_series_diff_second_var _).differentiableOn).mul ideal_restriction_norm_bound.cexp
  refine log_bound.congr fun z hz => ?_
  simp only [main_expression_two_var, coefficient_triple_product_identity H hψ, double_log_series_identity, upper_half_plane_coeq_complex h_map_im_eq.le (opaque_X_property_from_group_data z hz)]

theorem good_coefficient_system.continuous_on_product_half_plane (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) :
    ∃ C : ℝ, ContinuousOn (fun x : ℍ × ℍ => main_expression_two_var c ψ m₀ x.1 x.2)
      {x | C < x.1.im * x.2.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := coefficient_exponential_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  refine ⟨4 * D, fun x₀ hx₀ => ?_⟩
  have h1 := x₀.1.im_pos
  have h2 := x₀.2.im_pos
  have hx : 4 * D < x₀.1.im * x₀.2.im := hx₀
  have hY : D ≤ x₀.1.im / 2 * (x₀.2.im / 2) := by nlinarith
  set W : Set (ℂ × ℂ) := {w | x₀.1.im / 2 < w.1.im ∧ x₀.2.im / 2 < w.2.im} with hW
  have h_is_open_w : IsOpen W :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have h_norm_bound_20 := fun (x : ℕ × ZMod p × ℕ) (w : ℂ × ℂ) (hw : w ∈ W) =>
    two_var_coefficient_bound_via_imaginary hC hK (hc ψ hψ) (half_pos h1) (half_pos h2) hY hw.1 hw.2 x
  have ideal_restriction_norm_bound : ContinuousOn (fun w : ℂ × ℂ => ∑' x, double_log_expansion_term c ψ x w.1 w.2) W :=
    continuousOn_tsum (fun x w hw => (two_var_series_continuous x
        (((h_norm_bound_20 x w hw).1).trans_lt (by norm_num))).continuousWithinAt)
      (double_index_summability (by positivity) (exp_negative_less_than_one (half_pos h1)) (by positivity)
        (exp_negative_less_than_one (half_pos h2)) (3 / 2 * C))
      (fun x w hw => (h_norm_bound_20 x w hw).2)
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have log_bound : ContinuousOn (fun w : ℂ × ℂ => qParam p w.1 ^ (-weighted_cocycle_sum 0 c ψ m₀) *
      qParam p w.2 ^ (-weighted_cocycle_sum 1 c ψ m₀) * triple_euler_product c ψ m₀ w.1 w.2 *
        Complex.exp (∑' x, double_log_expansion_term c ψ x w.1 w.2)) W :=
    ((((hq.comp continuous_fst).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn.mul
      ((hq.comp continuous_snd).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn).mul
      fixed_m_series_continuous.continuousOn).mul (Complex.continuous_exp.comp_continuousOn ideal_restriction_norm_bound)
  have hcoe : Continuous fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)) :=
    (continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)
  have hmem : ((x₀.1 : ℂ), (x₀.2 : ℂ)) ∈ W := ⟨half_lt_self h1, half_lt_self h2⟩
  have hat := ContinuousAt.comp (f := fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)))
    (log_bound.continuousAt (h_is_open_w.mem_nhds hmem)) hcoe.continuousAt
  refine (hat.congr (Filter.Eventually.of_forall fun x => ?_)).continuousWithinAt
  simp only [Function.comp_apply, main_expression_two_var, coefficient_triple_product_identity H hψ, double_log_series_identity]

end modular_forms_core.E
