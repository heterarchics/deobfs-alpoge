module
public import Proofs.elliptic_curve_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace elliptic_torsion_valuation

section Cases

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

omit [Algebra F L] in
private lemma valuation_product_lt_one_implies_factor_lt_one {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1)
    (h : w.valuation L (a * b) < 1) : w.valuation L a < 1 ∨ w.valuation L b < 1 := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 := le_antisymm ha hc.1
  have e2 := le_antisymm hb hc.2
  rw [map_mul, e1, e2, one_mul] at h
  exact lt_irrefl _ h

omit [Algebra F L] in
private lemma relation_transitive_modular_pair_constructions {a b c r s : L} (h1 : w.valuation L (c - r * a) < w.valuation L b)
    (h2 : w.valuation L (r - s) < 1) (ha : w.valuation L a ≤ w.valuation L b)
    (hb : w.valuation L b ≠ 0) : w.valuation L (c - s * a) < w.valuation L b := by
  have e : c - s * a = (c - r * a) + (r - s) * a := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul]
  calc w.valuation L (r - s) * w.valuation L a
        ≤ w.valuation L (r - s) * w.valuation L b := mul_le_mul' le_rfl ha
    _ < 1 * w.valuation L b := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hb)
    _ = w.valuation L b := one_mul _

private lemma valuation_eigenvalue_fixed_point {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ) {z r : L}
    (hz : w.valuation L z ≤ 1) (hr : σ z = r * z) : w.valuation L (z * (r - 1)) < 1 := by
  have := hσ z hz
  rwa [hr, show r * z - z = z * (r - 1) by ring] at this

omit [Algebra F L] in
private lemma valuation_unit_cancellation_elliptic_torsion_valuation {u a : L} (hu : w.valuation L u = 1)
    (h : w.valuation L (u * a) < 1) : w.valuation L a < 1 := by
  rwa [map_mul, hu, one_mul] at h

omit [Algebra F L] in
private lemma valuation_sum_difference_bound_elliptic_torsion_valuation {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1) :
    w.valuation L (a - b) ≤ 1 ∧ w.valuation L (a + b) ≤ 1 :=
  ⟨le_trans (Valuation.map_sub _ _ _) (max_le ha hb),
    le_trans (Valuation.map_add _ _ _) (max_le ha hb)⟩

private lemma reduction_mod_p_contradiction (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    (hG : torsion_valuation_hypotheses w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_p_ne_zero_2 : P₀ ≠ 0)
    (h_x_nonneg : w.valuation L (x_plus_b2 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (filtered_set : (galois_action_on_affine_points W σ S).xRep ≠ S.xRep)
    (h1 : w.valuation L (x_plus_b2 _ (galois_action_on_affine_points W σ P₀) / x_plus_b2 _ P₀ - 1) < 1)
    (hχ : w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) / y_plus_a1x_a3 _ P₀ - 1) < 1 ∨
      w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) / y_plus_a1x_a3 _ P₀ + 1) < 1) : False := by
  have h_ne_zero_right : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hS0 : S ≠ 0 := by rintro rfl; exact filtered_set (by rw [map_zero])
  have h_galois_nonzero : galois_action_on_affine_points W σ S ≠ 0 := galois_preserves_nonzero_points W σ hS0
  have h_sigma_in_s : p • galois_action_on_affine_points W σ S = 0 := by rw [← map_nsmul, hS, map_zero]
  have h_trace_mem := valuation_y_exact_eq_delta hI left_kernel_of_one_minus_eps hG P₀ hP₀ h_p_ne_zero_2
  have xi_ne_zero : w.valuation L (x_plus_b2 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_x_nonneg; exact h_ne_zero_right h_x_nonneg.symm
  have h_cc_nonzero : w.valuation L (y_plus_a1x_a3 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_trace_mem; exact h_ne_zero_right h_trace_mem.symm
  have coeff_abs_le_x : w.valuation L (x_plus_b2 _ S) ≤ w.valuation L (x_plus_b2 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le
      (by rw [h_x_nonneg]; exact (valuation_bound_torsion hI hG S hS).1)
  have h_scaled_bound_12 : w.valuation L (y_plus_a1x_a3 _ S) ≤ w.valuation L (y_plus_a1x_a3 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le
      (by rw [h_trace_mem]; exact (valuation_bound_torsion hI hG S hS).2)
  have hX := relation_transitive_modular_pair_constructions (galois_x_coordinate_valuation_inequality hI hG hσ P₀ h_x_nonneg S hS) h1 coeff_abs_le_x xi_ne_zero
  rw [one_mul] at hX
  have h_entropy_subadd : w.valuation L (x_plus_b2 _ (galois_action_on_affine_points W σ S) - x_plus_b2 _ S) ^ 6 <
      w.valuation L (W.baseChange L).Δ := by
    rw [← h_x_nonneg]; exact pow_lt_pow_left₀ hX zero_le (by norm_num)
  rcases hχ with hc | hc
  · have hY := relation_transitive_modular_pair_constructions (galois_z_coordinate_valuation_inequality hI left_kernel_of_one_minus_eps hG hσ P₀ hP₀ h_p_ne_zero_2 S hS) hc h_scaled_bound_12 h_cc_nonzero
    rw [one_mul] at hY
    have h_valid_pair : w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ S) - y_plus_a1x_a3 _ S) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_trace_mem]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    exact filtered_set (by rw [torsion_injectivity_valuation left_kernel_of_one_minus_eps hG _ _ h_sigma_in_s hS h_galois_nonzero hS0 h_entropy_subadd h_valid_pair])
  · have hY := relation_transitive_modular_pair_constructions (s := -1) (galois_z_coordinate_valuation_inequality hI left_kernel_of_one_minus_eps hG hσ P₀ hP₀ h_p_ne_zero_2 S hS)
      (by rwa [sub_neg_eq_add]) h_scaled_bound_12 h_cc_nonzero
    have e : y_plus_a1x_a3 _ (galois_action_on_affine_points W σ S) - (-1) * y_plus_a1x_a3 _ S =
        y_plus_a1x_a3 _ (galois_action_on_affine_points W σ S) - y_plus_a1x_a3 _ (-S) := by
      rw [(x_plus_b2_neg_p _ S).2]; ring
    rw [e] at hY
    have h_valid_pair : w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ S) - y_plus_a1x_a3 _ (-S)) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_trace_mem]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    have h_pow_le_pow_6 : w.valuation L (x_plus_b2 _ (galois_action_on_affine_points W σ S) - x_plus_b2 _ (-S)) ^ 6 <
        w.valuation L (W.baseChange L).Δ := by rw [(x_plus_b2_neg_p _ S).1]; exact h_entropy_subadd
    have := torsion_injectivity_valuation left_kernel_of_one_minus_eps hG _ _ h_sigma_in_s (by rw [smul_neg, hS, neg_zero]) h_galois_nonzero
      (neg_ne_zero.2 hS0) h_pow_le_pow_6 h_valid_pair
    exact filtered_set (by rw [this, Affine.Point.xRep_neg])

end Cases

section section_scope_8

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

private lemma galois_action_valuation_dichotomy (hG : torsion_valuation_hypotheses w (W.baseChange L) p) {σ : L ≃ₐ[F] L}
    (hσ : galois_fixed_valuation w σ) {poly_family η α χ : L} (xi_ne_zero : poly_family ≠ 0) (h_cc_nonzero : η ≠ 0)
    (h_x_nonneg : w.valuation L poly_family ^ 6 = w.valuation L (W.baseChange L).Δ)
    (h_trace_mem : w.valuation L η ^ 4 = w.valuation L (W.baseChange L).Δ)
    (h_is_pull_family_3 : σ poly_family = α * poly_family) (h_sigma_eta : σ η = χ * η)
    (pm_intertwining : w.valuation L (α - 1) < 1 →
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) → False)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (α + 1) < 1 ∧ w.valuation L (χ ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (j_invariant_variant (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ w.valuation L (α - θ) < 1 ∧
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (j_invariant_variant (W.baseChange L)) < 1) := by
  obtain ⟨-, -, -, h_c_sq_bound, h_c6_eq, -⟩ := galois_fixes_curve_coefficients W σ
  set E := W.baseChange L with hE
  have hΔ := hG.hΔ
  have h_ne_zero_right : w.valuation L E.Δ ≠ 0 := by simpa using hΔ
  have h_val_nonzero_2 : w.valuation L poly_family ≠ 0 := by simpa using xi_ne_zero
  have h_val_ne_zero_2 : w.valuation L η ≠ 0 := by simpa using h_cc_nonzero
  obtain ⟨h2, h3, -⟩ := valuation_six_p_eq_one_decompose w p hG.reduction_coordinate_height_dichotomy
  have h_valuation_eq_2 : w.valuation L (σ poly_family) = w.valuation L poly_family :=
    (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1
      (by rw [h_x_nonneg]; exact galois_preserves_discriminant_valuation_power W hσ hΔ h_x_nonneg)
  have valuation_sigma_eta_eq : w.valuation L (σ η) = w.valuation L η :=
    (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1
      (by rw [h_trace_mem]; exact galois_preserves_discriminant_valuation_power W hσ hΔ h_trace_mem)
  have h_padic_val : w.valuation L α = 1 := by
    rw [h_is_pull_family_3, map_mul] at h_valuation_eq_2
    calc w.valuation L α = w.valuation L α * w.valuation L poly_family / w.valuation L poly_family := by
          rw [mul_div_assoc, div_self h_val_nonzero_2, mul_one]
      _ = 1 := by rw [h_valuation_eq_2, div_self h_val_nonzero_2]
  have chi_v_eq : w.valuation L χ = 1 := by
    rw [h_sigma_eta, map_mul] at valuation_sigma_eta_eq
    calc w.valuation L χ = w.valuation L χ * w.valuation L η / w.valuation L η := by
          rw [mul_div_assoc, div_self h_val_ne_zero_2, mul_one]
      _ = 1 := by rw [valuation_sigma_eta_eq, div_self h_val_ne_zero_2]
  have h_embed_exists : χ ≠ 0 := by intro h; rw [h, map_zero] at chi_v_eq; exact zero_ne_one chi_v_eq
  have valuation_chi_sq : w.valuation L (χ ^ 2) = 1 := by rw [map_pow, chi_v_eq, one_pow]
  have h_weight_bound_3 : w.valuation L (1728 : L) = 1 := by
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have h_exists_poly : w.valuation L (poly_family ^ 3 / η ^ 2) = 1 := by
    have : w.valuation L poly_family ^ 3 = w.valuation L η ^ 2 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1
        (by rw [← pow_mul, ← pow_mul]; norm_num; rw [h_x_nonneg, h_trace_mem])
    rw [map_div₀, map_pow, map_pow, this, div_self (pow_ne_zero _ h_val_ne_zero_2)]
  have hrel : E.c₄ ^ 3 / E.Δ - E.c₆ ^ 2 / E.Δ = 1728 := by
    rw [div_sub_div_same, ← E.c_relation, mul_div_assoc, div_self hΔ, mul_one]
  have h_vec_mul_zero : w.valuation L (E.c₄ ^ 3 / E.Δ) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hG.hc zero_le
  have nat_abs_bound : w.valuation L (E.c₆ ^ 2 / E.Δ) ≤ 1 := by
    have e : E.c₆ ^ 2 / E.Δ = E.c₄ ^ 3 / E.Δ - 1728 := by rw [← hrel]; ring
    rw [e]; exact (valuation_sum_difference_bound_elliptic_torsion_valuation h_vec_mul_zero h_weight_bound_3.le).1
  have hunit : w.valuation L (E.Δ / η ^ 4) = 1 := by
    rw [map_div₀, map_pow, h_trace_mem, div_self h_ne_zero_right]
  have h_divisibility : w.valuation L (E.c₄ * poly_family / η ^ 2) ^ 3 = w.valuation L (E.c₄ ^ 3 / E.Δ) := by
    rw [← map_pow, show (E.c₄ * poly_family / η ^ 2) ^ 3 =
        E.c₄ ^ 3 / E.Δ * (E.Δ / η ^ 4) * (poly_family ^ 3 / η ^ 2) by field_simp,
      map_mul, map_mul, h_exists_poly, hunit, mul_one, mul_one]
  have hdc_2 : w.valuation L (E.c₆ / η ^ 2) ^ 2 = w.valuation L (E.c₆ ^ 2 / E.Δ) := by
    rw [← map_pow, show (E.c₆ / η ^ 2) ^ 2 = E.c₆ ^ 2 / E.Δ * (E.Δ / η ^ 4) by field_simp,
      map_mul, hunit, mul_one]
  have h_valuation_bound_17 : w.valuation L (E.c₄ * poly_family / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le (by rw [h_divisibility, one_pow]; exact h_vec_mul_zero)
  have valuation_bound_2 : w.valuation L (E.c₆ / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [hdc_2, one_pow]; exact nat_abs_bound)
  have analytic_equiv_property_implication : w.valuation L (α ^ 3 - χ ^ 2) < 1 := by
    have hr : σ (poly_family ^ 3 / η ^ 2) = α ^ 3 / χ ^ 2 * (poly_family ^ 3 / η ^ 2) := by
      rw [map_div₀, map_pow, map_pow, h_is_pull_family_3, h_sigma_eta]; field_simp
    have := valuation_unit_cancellation_elliptic_torsion_valuation h_exists_poly (valuation_eigenvalue_fixed_point hσ h_exists_poly.le hr)
    rw [show α ^ 3 - χ ^ 2 = χ ^ 2 * (α ^ 3 / χ ^ 2 - 1) by field_simp, map_mul, valuation_chi_sq, one_mul]
    exact this
  have hb : w.valuation L (E.c₆ / η ^ 2 * (1 - χ ^ 2)) < 1 := by
    have hr : σ (E.c₆ / η ^ 2) = 1 / χ ^ 2 * (E.c₆ / η ^ 2) := by
      rw [map_div₀, map_pow, h_sigma_eta, h_c6_eq]; field_simp
    have := valuation_eigenvalue_fixed_point hσ valuation_bound_2 hr
    rw [show E.c₆ / η ^ 2 * (1 - χ ^ 2) = χ ^ 2 * (E.c₆ / η ^ 2 * (1 / χ ^ 2 - 1)) by
      field_simp, map_mul, valuation_chi_sq, one_mul]
    exact this
  have hc : w.valuation L (E.c₄ * poly_family / η ^ 2 * (α - χ ^ 2)) < 1 := by
    have hr : σ (E.c₄ * poly_family / η ^ 2) = α / χ ^ 2 * (E.c₄ * poly_family / η ^ 2) := by
      rw [map_div₀, map_mul, map_pow, h_is_pull_family_3, h_sigma_eta, h_c_sq_bound]; field_simp
    have := valuation_eigenvalue_fixed_point hσ h_valuation_bound_17 hr
    rw [show E.c₄ * poly_family / η ^ 2 * (α - χ ^ 2) =
        χ ^ 2 * (E.c₄ * poly_family / η ^ 2 * (α / χ ^ 2 - 1)) by field_simp, map_mul, valuation_chi_sq, one_mul]
    exact this
  have h_val_sum_bound := valuation_sum_difference_bound_elliptic_torsion_valuation h_padic_val.le (le_of_eq (map_one _))
  have h_val_bound_11 := valuation_sum_difference_bound_elliptic_torsion_valuation chi_v_eq.le (le_of_eq (map_one _))
  have h_j_def_2 : j_invariant_variant E = E.c₄ ^ 3 / E.Δ := rfl
  rcases lt_or_eq_of_le nat_abs_bound with hK | hK
  · have hJ1 : w.valuation L (E.c₄ ^ 3 / E.Δ) = 1 := by
      refine le_antisymm h_vec_mul_zero (not_lt.1 fun left_kernel_of_one_minus_eps => ?_)
      have := Valuation.map_sub_lt _ left_kernel_of_one_minus_eps hK
      rw [hrel, h_weight_bound_3] at this
      exact lt_irrefl _ this
    have valuation_eq_one_4 : w.valuation L (E.c₄ * poly_family / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_divisibility, hJ1, one_pow])
    have hc' := valuation_unit_cancellation_elliptic_torsion_valuation valuation_eq_one_4 hc
    have h_inter_prop : w.valuation L (α * ((α - 1) * (α + 1))) < 1 := by
      rw [show α * ((α - 1) * (α + 1)) = (α ^ 3 - χ ^ 2) - (α - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ analytic_equiv_property_implication hc'
    have theta_series_eq : w.valuation L (χ ^ 2 - α) < 1 := by rwa [Valuation.map_sub_swap]
    rcases valuation_product_lt_one_implies_factor_lt_one h_val_sum_bound.1 h_val_sum_bound.2 (valuation_unit_cancellation_elliptic_torsion_valuation h_padic_val h_inter_prop) with hm | hp1
    · exfalso
      refine pm_intertwining hm (valuation_product_lt_one_implies_factor_lt_one h_val_bound_11.1 h_val_bound_11.2 ?_)
      rw [show (χ - 1) * (χ + 1) = (χ ^ 2 - α) + (α - 1) by ring]
      exact Valuation.map_add_lt _ theta_series_eq hm
    · left
      refine ⟨hp1, ?_, ?_, ?_⟩
      · rw [show χ ^ 2 + 1 = (χ ^ 2 - α) + (α + 1) by ring]
        exact Valuation.map_add_lt _ theta_series_eq hp1
      · rw [map_div₀, map_pow, div_eq_one_iff_eq h_ne_zero_right] at hJ1; exact hJ1
      · rw [h_j_def_2, show E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ by rw [← hrel]; ring]
        exact hK
  · have h_valuation_eq_one : w.valuation L (E.c₆ / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1 (by rw [hdc_2, hK, one_pow])
    have hb' := valuation_unit_cancellation_elliptic_torsion_valuation h_valuation_eq_one hb
    have h_valuation_lt : w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1 := by
      refine valuation_product_lt_one_implies_factor_lt_one h_val_bound_11.1 h_val_bound_11.2 ?_
      rw [show (χ - 1) * (χ + 1) = -(1 - χ ^ 2) by ring, Valuation.map_neg]
      exact hb'
    have hα1 : ¬ w.valuation L (α - 1) < 1 := fun h => pm_intertwining h h_valuation_lt
    have h_valuation_lt_one_3 : w.valuation L (E.c₄ ^ 3 / E.Δ) < 1 := by
      refine lt_of_le_of_ne h_vec_mul_zero fun hJ1 => hα1 ?_
      have valuation_eq_one_4 : w.valuation L (E.c₄ * poly_family / η ^ 2) = 1 :=
        (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_divisibility, hJ1, one_pow])
      have hc' := valuation_unit_cancellation_elliptic_torsion_valuation valuation_eq_one_4 hc
      rw [show α - 1 = (α - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ hc' hb'
    have val_eq_one_2 : w.valuation L (α - 1) = 1 := le_antisymm h_val_sum_bound.1 (not_lt.1 hα1)
    have h31 : w.valuation L ((α - 1) * (α ^ 2 + α + 1)) < 1 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = (α ^ 3 - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ analytic_equiv_property_implication hb'
    have hq := valuation_unit_cancellation_elliptic_torsion_valuation val_eq_one_2 h31
    set θ₁ := ξ ^ 4 with hθ₁
    have h_last_4 : θ₁ ^ 3 = 1 := by rw [hθ₁, ← pow_mul]; exact hξ.pow_eq_one
    have theta_ne_zero : θ₁ ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hθ : θ₁ ^ 2 + θ₁ + 1 = 0 := by
      have : (θ₁ - 1) * (θ₁ ^ 2 + θ₁ + 1) = 0 := by rw [← sub_eq_zero.2 h_last_4]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 theta_ne_zero)
    have val_map_eq_theta : w.valuation L θ₁ = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1
        (by rw [← map_pow, h_last_4, map_one, one_pow])
    have h_val_theta_sq : w.valuation L (θ₁ ^ 2) = 1 := by rw [map_pow, val_map_eq_theta, one_pow]
    have hf : w.valuation L ((α - θ₁) * (α - θ₁ ^ 2)) < 1 := by
      rw [show (α - θ₁) * (α - θ₁ ^ 2) = α ^ 2 + α + 1 + (θ₁ - 1 - α) * (θ₁ ^ 2 + θ₁ + 1) by
        ring, hθ, mul_zero, add_zero]
      exact hq
    have hJ' : w.valuation L (j_invariant_variant E) < 1 := by rw [h_j_def_2]; exact h_valuation_lt_one_3
    have hK' : w.valuation L E.c₆ ^ 2 = w.valuation L E.Δ := by
      rw [map_div₀, map_pow, div_eq_one_iff_eq h_ne_zero_right] at hK; exact hK
    right
    rcases valuation_product_lt_one_implies_factor_lt_one (valuation_sum_difference_bound_elliptic_torsion_valuation h_padic_val.le val_map_eq_theta.le).1 (valuation_sum_difference_bound_elliptic_torsion_valuation h_padic_val.le h_val_theta_sq.le).1 hf with
      h | h
    · exact ⟨θ₁, hθ, h, h_valuation_lt, hK', hJ'⟩
    · exact ⟨θ₁ ^ 2, by linear_combination (θ₁ ^ 2 - θ₁ + 1) * hθ, h, h_valuation_lt, hK', hJ'⟩

lemma galois_torsion_valuation_dichotomy (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    (hG : torsion_valuation_hypotheses w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_p_ne_zero_2 : P₀ ≠ 0)
    (h_x_nonneg : w.valuation L (x_plus_b2 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (filtered_set : (galois_action_on_affine_points W σ S).xRep ≠ S.xRep)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (x_plus_b2 _ (galois_action_on_affine_points W σ P₀) / x_plus_b2 _ P₀ + 1) < 1 ∧
      w.valuation L ((y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) / y_plus_a1x_a3 _ P₀) ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (j_invariant_variant (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧
      w.valuation L (x_plus_b2 _ (galois_action_on_affine_points W σ P₀) / x_plus_b2 _ P₀ - θ) < 1 ∧
      (w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) / y_plus_a1x_a3 _ P₀ - 1) < 1 ∨
        w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) / y_plus_a1x_a3 _ P₀ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (j_invariant_variant (W.baseChange L)) < 1) := by
  have h_ne_zero_right : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have h_trace_mem := valuation_y_exact_eq_delta hI left_kernel_of_one_minus_eps hG P₀ hP₀ h_p_ne_zero_2
  have xi_ne_zero : x_plus_b2 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_x_nonneg; exact h_ne_zero_right h_x_nonneg.symm
  have h_cc_nonzero : y_plus_a1x_a3 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_trace_mem; exact h_ne_zero_right h_trace_mem.symm
  refine galois_action_valuation_dichotomy hG hσ xi_ne_zero h_cc_nonzero h_x_nonneg h_trace_mem ?_ ?_
    (reduction_mod_p_contradiction hI left_kernel_of_one_minus_eps hG hσ P₀ hP₀ h_p_ne_zero_2 h_x_nonneg S hS filtered_set) ξ hξ
  · rw [div_mul_cancel₀ _ xi_ne_zero, (galois_commutes_with_x_and_z_coordinates W σ P₀).1]
  · rw [div_mul_cancel₀ _ h_cc_nonzero, (galois_commutes_with_x_and_z_coordinates W σ P₀).2]

end section_scope_8

end elliptic_torsion_valuation

end valuation_height_bounds_4
