import Proofs.schanuel_height_determinant
import Proofs.height_one_place_valuation
import Proofs.padic_valuation_decomp
import Proofs.galois_resolvent_valuation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open NumberField IsDedekindDomain witt_vector_height_assembly.hensel_lift_transcendence
  witt_vector_height_assembly.valuation_transfer_main

namespace adic_absolute_value

section Base
variable {L : Type} [Field L] [NumberField L]

def adic_base_value (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 /
    (number_field_height_closure.height_one_valuation_log w (q : L) : ℝ)), by positivity⟩

theorem adic_base_gt_one_adic_absolute_value_2 {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) : 1 <
    adic_base_value w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast valuation_transfer_main.height_one_place_valuation.int_valuation_of_residue_char_positive hw))

theorem adic_abv_formula {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) {y : L} (hy :
    y ≠ 0) :
    w.adicAbv (adic_base_gt_one_adic_absolute_value_2 hw) y = (q : ℝ) ^ (-number_field_height_closure.valuation_ratio w q y) := by
  have boolean_component_weight : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (adic_base_gt_one_adic_absolute_value_2 hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow]
  have h1 : (WithZero.unzero boolean_component_weight).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero boolean_component_weight]
    rfl
  rw [h1, show ((adic_base_value w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (number_field_height_closure.height_one_valuation_log w (q : L) : ℝ))
      from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [number_field_height_closure.valuation_ratio, number_field_height_closure.height_one_valuation_log]
  push_cast
  ring

end Base

section coprime_polynomial_existence
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def adic_abs_comp_embedding (ψ : F →ₐ[ℚ] L) {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) :
    AbsoluteValue F ℝ :=
  (w.adicAbv (adic_base_gt_one_adic_absolute_value_2 hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem adic_abs_comp_formula (ψ : F →ₐ[ℚ] L) {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w
    q) {y : F} (hy : y ≠ 0) :
    adic_abs_comp_embedding ψ hw y = (q : ℝ) ^ (-number_field_height_closure.valuation_ratio w q (ψ y)) :=
  adic_abv_formula hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem adic_abs_nonarchimedean (ψ : F →ₐ[ℚ] L) {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw :
    number_field_height_closure.prime_in_valuation_ideal w q) :
    IsNonarchimedean (adic_abs_comp_embedding ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (adic_base_gt_one_adic_absolute_value_2 hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem adic_abs_extends_padic (ψ : F →ₐ[ℚ] L) {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w
    q) (z : ℚ) :
    adic_abs_comp_embedding ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (number_field_height_closure.height_one_valuation_log w (q : L) : ℝ) ≠ 0 :=
      by exact_mod_cast (valuation_transfer_main.height_one_place_valuation.int_valuation_of_residue_char_positive hw).ne'
  rw [adic_abs_comp_formula ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, number_field_height_closure.valuation_ratio,
      valuation_transfer_main.valuation_padic_decomposition.valuation_of_rat_eq_padic_times_prime hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem log_adic_abs_formula (ψ : F →ₐ[ℚ] L) {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw :
    number_field_height_closure.prime_in_valuation_ideal w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (adic_abs_comp_embedding ψ hw y) = number_field_height_closure.valuation_ratio w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [adic_abs_comp_formula ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end coprime_polynomial_existence

theorem max_positive_parts_inequality (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤
    max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith

section equiv_structure
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem valuation_ratio_formula_adic_absolute_value_2 {ψ : F →ₐ[ℚ] L} {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal
    w q) {P : number_field_height_closure.height_one_spectrum_number_field_height_closure F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    number_field_height_closure.valuation_ratio w q (ψ y) = (number_field_height_closure.height_one_valuation_log P y : ℝ) / (number_field_height_closure.height_one_valuation_log P
        (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have h_val_ne_zero : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have pi_ne_zero_2 : π ≠ 0 := (Valuation.ne_zero_iff _).1 h_val_ne_zero
  have h_psi_ne_zero_2 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 pi_ne_zero_2
  have key : ∀ z : F, z ≠ 0 → number_field_height_closure.height_one_valuation_log w (ψ z) = number_field_height_closure.height_one_valuation_log P z *
      number_field_height_closure.height_one_valuation_log w (ψ π) := by
    intro z hz
    have h_val_bound : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ number_field_height_closure.height_one_valuation_log P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ pi_ne_zero_2)
    have nonvanishing_log_representation : WithZero.log (P.valuation F (z / π ^ number_field_height_closure.height_one_valuation_log P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div h_val_bound (zpow_ne_zero _ h_val_ne_zero), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [number_field_height_closure.height_one_valuation_log]
    have surj_witness : P.valuation F (z / π ^ number_field_height_closure.height_one_valuation_log P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), nonvanishing_log_representation,
          WithZero.exp_zero]
    have hwu := (valuation_transfer_main.height_one_place_valuation.valuation_eq_one_preserved_under_embedding hP hu).1 surj_witness
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have h_w_eq_inv : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 h_psi_ne_zero_2
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ h_w_eq_inv),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show number_field_height_closure.height_one_valuation_log w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show number_field_height_closure.height_one_valuation_log w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have h_val_lt_one_3 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < number_field_height_closure.height_one_valuation_log w (ψ π) := valuation_transfer_main.galois_resolvent_valuation.valuation_lt_one_implies_positive_appears w h_psi_ne_zero_2 ((hP
      π).1 h_val_lt_one_3)
  have hq : number_field_height_closure.height_one_valuation_log w (q : L) = number_field_height_closure.height_one_valuation_log P (q : F) * number_field_height_closure.height_one_valuation_log w
      (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [number_field_height_closure.valuation_ratio, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem valuation_of_q_positive_adic_absolute_value_2 {ψ : F →ₐ[ℚ] L} {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal
    w q) {P : number_field_height_closure.height_one_spectrum_number_field_height_closure F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < number_field_height_closure.height_one_valuation_log P (q :
        F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (valuation_transfer_main.height_one_place_valuation.valuation_lt_one_iff_in_ideal_height_one_place_valuation w q).2 hw.2
  exact valuation_transfer_main.galois_resolvent_valuation.valuation_lt_one_implies_positive_appears P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem valuation_max_bound_adic_absolute_value_2 (ψ : F →ₐ[ℚ] L) {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal
    w q) {y : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) :
    number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ y) ≤ max (number_field_height_closure.valuation_ratio w q
        (ψ y)) (number_field_height_closure.valuation_ratio w q (ψ (1 - y))) := by
  unfold number_field_height_closure.truncated_valuation_sum
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply max_positive_parts_inequality
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : adic_abs_comp_embedding ψ hw y < 1 := by
    rw [adic_abs_comp_formula ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : adic_abs_comp_embedding ψ hw (1 - y) < 1 := by
    rw [adic_abs_comp_formula ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := adic_abs_nonarchimedean ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end equiv_structure

end adic_absolute_value

open adic_absolute_value in
theorem schanuel_padic_conjunction_instance : adic_absolute_value := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 h_intro_b hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
  have moller_character_formula : 0 < d := hd ▸ Module.finrank_pos
  have log_height_rational_bound := adic_abs_extends_padic ψ hw
  set A := adic_abs_comp_embedding ψ hw with hA
  have h_log_deriv_bound : ∀ f ∈ 𝒮, A (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [log_height_rational_bound]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 h_intro_b (Or.inl (adic_abs_nonarchimedean ψ hw)) h_log_deriv_bound
  have j_inv_variant_div : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = number_field_height_closure.valuation_ratio w q (ψ x₀) := log_adic_abs_formula ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = number_field_height_closure.valuation_ratio w q (ψ (1 - x₀)) :=
      log_adic_abs_formula ψ hw j_inv_variant_div
  have lc : -Real.logb q (A (hensel_lift_transcendence.ratio_mod_p x₀ u)) = number_field_height_closure.valuation_ratio w q (ψ (hensel_lift_transcendence.ratio_mod_p x₀
      u)) := log_adic_abs_formula ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos j_inv_variant_div
  have pc : 0 < A (hensel_lift_transcendence.ratio_mod_p x₀ u) := A.pos hs
  have hcusp := valuation_max_bound_adic_absolute_value_2 ψ hw hx0 hx1
  have exists_orthogonal_nilpotent_element : Real.logb q (min (A x₀) (A (1 - x₀))) ≤
      -max (number_field_height_closure.valuation_ratio w q (ψ x₀)) (number_field_height_closure.valuation_ratio w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (number_field_height_closure.valuation_ratio w q (ψ x₀)) (number_field_height_closure.valuation_ratio w q (ψ (1 -
        x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun h_q_in_omega_set => ?_, fun h_q_in_omega_set ρ hρ hcong complex_sign_to_zmod2 P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, log_height_rational_bound, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero),
          padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg zero_character_bounded_denominator.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have nonvanishing_log_representation := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow,
        Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow zero_character_bounded_denominator hq.ne'] at nonvanishing_log_representation
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 h_q_in_omega_set log_height_rational_bound
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, adic_abs_comp_formula ψ hw hx0]
      simp [number_field_height_closure.valuation_ratio, number_field_height_closure.height_one_valuation_log, complex_sign_to_zmod2]
    have hlt := (h2 q hw.1 h_q_in_omega_set log_height_rational_bound).2 ρ hρ hcong hA1
    have hpos : 0 < number_field_height_closure.valuation_ratio w q (ψ (hensel_lift_transcendence.ratio_mod_p x₀ u)) := by
      rw [hA, adic_abs_comp_formula ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have h_pow_bound_3 : (0 : ℝ) < number_field_height_closure.height_one_valuation_log P (q : F) := by exact_mod_cast valuation_of_q_positive_adic_absolute_value_2 hw hP
    rw [valuation_ratio_formula_adic_absolute_value_2 hw hP hs] at hpos ⊢
    have hPs : 0 < number_field_height_closure.height_one_valuation_log P (hensel_lift_transcendence.ratio_mod_p x₀ u) :=
        by exact_mod_cast (div_pos_iff_of_pos_right h_pow_bound_3).1 hpos
    have base_change_bound : (1 : ℝ) ≤ number_field_height_closure.height_one_valuation_log P (hensel_lift_transcendence.ratio_mod_p x₀ u) :=
        by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right base_change_bound h_pow_bound_3.le

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
