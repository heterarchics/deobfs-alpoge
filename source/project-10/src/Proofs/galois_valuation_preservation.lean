module
public import Proofs.galois_height_averaging
public import Proofs.witt_valuation_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.subalgebra_extension_existence

variable {L : Type} [Field L] [NumberField L]

theorem valuation_of_one_algebraic_height_bounds_5 (w : well_typed_assignment L) : to_fin_conversion w (1 : L) = 0 := by
  unfold to_fin_conversion
  rw [map_one, WithZero.log_one, neg_zero]

theorem valuation_of_inverse_algebraic_height_bounds_5 (w : well_typed_assignment L) {y : L} (hy : y ≠ 0) : to_fin_conversion w y⁻¹ = -to_fin_conversion w y := by
  have h := valuation_multiplicative_witt_coefficient_bounds w hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, valuation_of_one_algebraic_height_bounds_5] at h
  omega

theorem valuation_bounded_under_galois {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (hγ : valuation_approximately_fixed w γ) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (γ y) ≤ 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_le _ (hγ y hy).le hy

theorem valuation_lt_one_preserved_under_equiv {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (hγ : valuation_approximately_fixed w γ) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (γ y) < 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_lt _ (hγ y hy.le) hy

theorem valuation_nonneg_preserved_under_equiv {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (hγ : valuation_approximately_fixed w γ) {y : L} (hy : y ≠ 0)
    (h : 0 ≤ to_fin_conversion w y) : 0 ≤ to_fin_conversion w (γ y) :=
  (valuation_unit_characterization_witt_coefficient_bounds w ((map_ne_zero γ).2 hy)).1.1
    (valuation_bounded_under_galois hγ ((valuation_unit_characterization_witt_coefficient_bounds w hy).1.2 h))

theorem valuation_pos_preserved_under_equiv {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (hγ : valuation_approximately_fixed w γ) {y : L} (hy : y ≠ 0)
    (h : 0 < to_fin_conversion w y) : 0 < to_fin_conversion w (γ y) := by
  have gamma_fixes_y : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have boolean_component_weight : w.valuation L y < 1 := lt_of_le_of_ne ((valuation_unit_characterization_witt_coefficient_bounds w hy).1.2 h.le)
    fun he => by
      have := (valuation_unit_characterization_witt_coefficient_bounds w hy).2.1 he
      omega
  have hv' := valuation_lt_one_preserved_under_equiv hγ boolean_component_weight
  have h1 := (valuation_unit_characterization_witt_coefficient_bounds w gamma_fixes_y).1.1 hv'.le
  have h2 : to_fin_conversion w (γ y) ≠ 0 := fun h0 => hv'.ne ((valuation_unit_characterization_witt_coefficient_bounds w gamma_fixes_y).2.2 h0)
  omega

theorem valuation_eq_preserved_under_equiv {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (hγ : valuation_approximately_fixed w γ) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : to_fin_conversion w y = to_fin_conversion w z) : to_fin_conversion w (γ y) = to_fin_conversion w (γ z) := by
  have gamma_fixes_y : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have h_vanishing_3 : γ z ≠ 0 := (map_ne_zero γ).2 hz
  have a := valuation_nonneg_preserved_under_equiv hγ (div_ne_zero hy hz) (by rw [valuation_quotient_witt_coefficient_bounds w hy hz]; omega)
  have b := valuation_nonneg_preserved_under_equiv hγ (div_ne_zero hz hy) (by rw [valuation_quotient_witt_coefficient_bounds w hz hy]; omega)
  rw [map_div₀, valuation_quotient_witt_coefficient_bounds w gamma_fixes_y h_vanishing_3] at a
  rw [map_div₀, valuation_quotient_witt_coefficient_bounds w h_vanishing_3 gamma_fixes_y] at b
  omega

theorem valuation_multiplicative_under_equiv {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (hγ : valuation_approximately_fixed w γ) {π : L} (hπ : to_fin_conversion w π = 1)
    {y : L} (hy : y ≠ 0) : to_fin_conversion w (γ y) = to_fin_conversion w y * to_fin_conversion w (γ π) := by
  have pi_ne_zero_2 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [to_fin_conversion] at hπ
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (to_fin_conversion w y)
  · have h1 : to_fin_conversion w y = to_fin_conversion w (π ^ n) := by rw [valuation_power_witt_coefficient_bounds, hπ, hn, mul_one]
    rw [valuation_eq_preserved_under_equiv hγ hy (pow_ne_zero                   n pi_ne_zero_2) h1, map_pow, valuation_power_witt_coefficient_bounds, hn]
  · have h1 : to_fin_conversion w y⁻¹ = to_fin_conversion w (π ^ n) := by rw [valuation_of_inverse_algebraic_height_bounds_5 w hy, valuation_power_witt_coefficient_bounds, hπ, hn, mul_one, neg_neg]
    have h2 := valuation_eq_preserved_under_equiv hγ (inv_ne_zero                 hy) (pow_ne_zero n pi_ne_zero_2) h1
    rw [map_inv₀, valuation_of_inverse_algebraic_height_bounds_5 w ((map_ne_zero              γ).2 hy), map_pow, valuation_power_witt_coefficient_bounds] at h2
    rw [hn]
    linear_combination -h2

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

theorem bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.galois_invariant_valuation_instance : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.galois_invariant_valuation := by
  intro L _ _ w γ hγ y
  obtain ⟨π, h_val_lt_one⟩ := w.valuation_exists_uniformizer L
  have hπ : bounded_height_framework.height_bound_implications.Core.to_fin_conversion w π = 1 := by
    unfold bounded_height_framework.height_bound_implications.Core.to_fin_conversion
    rw [h_val_lt_one]
    simp
  have pi_ne_zero_2 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [bounded_height_framework.height_bound_implications.Core.to_fin_conversion] at hπ
  have hk : 0 < bounded_height_framework.height_bound_implications.Core.to_fin_conversion w (γ π) :=
    bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.valuation_pos_preserved_under_equiv hγ pi_ne_zero_2 (by rw [hπ]; exact one_pos)
  have h1 := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.valuation_multiplicative_under_equiv hγ hπ ((map_ne_zero γ.symm).2 pi_ne_zero_2)
  rw [AlgEquiv.apply_symm_apply, hπ] at h1
  have from_membership : bounded_height_framework.height_bound_implications.Core.to_fin_conversion w (γ π) = 1 := by
    have ha : 1 ≤ bounded_height_framework.height_bound_implications.Core.to_fin_conversion w (γ.symm π) := by
      by_contra hc
      have hc' : bounded_height_framework.height_bound_implications.Core.to_fin_conversion w (γ.symm π) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hc' hk.le]
    have hk' : 1 ≤ bounded_height_framework.height_bound_implications.Core.to_fin_conversion w (γ π) := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hk')]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h2 := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.valuation_multiplicative_under_equiv hγ hπ hy
    rw [from_membership, mul_one] at h2
    unfold bounded_height_framework.height_bound_implications.Core.to_fin_conversion at h2
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 ((map_ne_zero γ).2 hy)),
      ← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)]
    congr 1
    omega
