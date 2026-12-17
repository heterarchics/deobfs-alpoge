import Mathlib
import Proofs.matrix_content_modular_forms
import Proofs.discriminant_cusp_form
import Proofs.weierstrass_j_invariant_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

open UpperHalfPlane
open scoped MatrixGroups

abbrev int_2x2_matrix : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem matrix_entrywise_equality {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : int_2x2_matrix) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem left_mult_preserves_divisibility {A : int_2x2_matrix} (B : int_2x2_matrix) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem right_mult_preserves_divisibility {A : int_2x2_matrix} (B : int_2x2_matrix) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem sl2_left_mult_preserves_property (γ : SL(2, ℤ)) {A : int_2x2_matrix} (h : unit_coefficient_in_valuation_ring A) : unit_coefficient_in_valuation_ring ((γ : int_2x2_matrix) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : int_2x2_matrix) * ((γ : int_2x2_matrix) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact left_mult_preserves_divisibility _ hk

theorem sl2_right_mult_preserves_property (γ : SL(2, ℤ)) {A : int_2x2_matrix} (h : unit_coefficient_in_valuation_ring A) : unit_coefficient_in_valuation_ring (A * (γ : int_2x2_matrix)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : int_2x2_matrix)) * ((γ⁻¹ : SL(2, ℤ)) : int_2x2_matrix) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact right_mult_preserves_divisibility _ hk

theorem elementary_matrix_has_property (N : ℤ) : unit_coefficient_in_valuation_ring (digit_weighted_with_piecewise_gamma N) := fun k h => isUnit_of_dvd_one (by simpa [digit_weighted_with_piecewise_gamma] using h 1 1)

theorem coprime_linear_combination_exists (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have quadratic_form_real_part_nonnegativity : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨quadratic_form_real_part_nonnegativity.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have number_field_height_bound_main : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast quadratic_form_real_part_nonnegativity.ne'))
  have coprime_gcd : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact number_field_height_bound_main.add_mul_left_left _
  obtain ⟨v, boolean_component_weight⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ coprime_gcd)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val boolean_component_weight
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have h_forall_k_j : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := h_forall_k_j
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

namespace abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

open UpperHalfPlane
open scoped MatrixGroups

theorem det_one_implies_sl2 (A : int_2x2_matrix) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : int_2x2_matrix) = A := ⟨⟨A, h⟩, rfl⟩

theorem factorization_via_sl2_and_diagonal (g : int_2x2_matrix) (hg : unit_coefficient_in_valuation_ring g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : int_2x2_matrix) * digit_weighted_with_piecewise_gamma g.det * (γ : int_2x2_matrix) := by
  set N := g.det with card_def_2
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [card_def_2, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨h_gamma_nonneg, h_diag_bound_2⟩ := det_one_implies_sl2 !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨h_det_one, det_one_implies⟩ := det_one_implies_sl2 !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (h_gamma_nonneg : int_2x2_matrix) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [h_diag_bound_2, Matrix.mul_fin_two]
    exact matrix_entrywise_equality (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have h_det_nonzero : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, h_gamma_nonneg.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [card_def_2, h]; ring
  have moller_character_formula : 0 < d := by
    rw [h_det_nonzero] at hN; exact pos_of_mul_pos_right hN he0.le
  have shift_span_pair_third : unit_coefficient_in_valuation_ring (!![e, b; 0, d] : int_2x2_matrix) := hA ▸ sl2_left_mult_preserves_property h_gamma_nonneg hg
  obtain ⟨x, hx⟩ := coprime_linear_combination_exists e b d moller_character_formula he0 (fun k h1 h2 h3 => shift_span_pair_third k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨h_gamma_lt, h_gamma_bound_6⟩ := det_one_implies_sl2 !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_det_one_sl2, h_sl2_mem⟩ := det_one_implies_sl2 !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_intro_104, bounded_shift⟩ := det_one_implies_sl2 !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨theta_function_properties_trace_identities_and_valuation_bounds, local_smoothness⟩ := det_one_implies_sl2 !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨index_type_c, term_njquos⟩ := det_one_implies_sl2 !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := det_one_implies_sl2 !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (h_det_one : int_2x2_matrix) * (h_gamma_nonneg : int_2x2_matrix) = 1 := by
    rw [det_one_implies, h_diag_bound_2, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_entrywise_equality (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (h_gamma_lt : int_2x2_matrix) * (h_det_one_sl2 : int_2x2_matrix) = 1 := by
    rw [h_gamma_bound_6, h_sl2_mem, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_entrywise_equality (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : int_2x2_matrix) * (h_gamma_lt : int_2x2_matrix) =
      (h_intro_104 : int_2x2_matrix) * ((theta_function_properties_trace_identities_and_valuation_bounds : int_2x2_matrix) * digit_weighted_with_piecewise_gamma N * (index_type_c : int_2x2_matrix) * (T' : int_2x2_matrix)) := by
    rw [h_gamma_bound_6, bounded_shift, local_smoothness, term_njquos, hT', digit_weighted_with_piecewise_gamma]
    simp only [Matrix.mul_fin_two]
    exact matrix_entrywise_equality (by ring) (by linear_combination e * hus + s' * h_det_nonzero) (by ring)
      (by linear_combination (-u) * h_det_nonzero)
  refine ⟨index_type_c * T' * h_det_one_sl2, h_det_one * h_intro_104 * theta_function_properties_trace_identities_and_valuation_bounds, ?_⟩
  calc g = ((h_det_one : int_2x2_matrix) * (h_gamma_nonneg : int_2x2_matrix)) * g * ((h_gamma_lt : int_2x2_matrix) * (h_det_one_sl2 : int_2x2_matrix)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (h_det_one : int_2x2_matrix) * (((h_gamma_nonneg : int_2x2_matrix) * g) * (h_gamma_lt : int_2x2_matrix)) * (h_det_one_sl2 : int_2x2_matrix) := by
        simp only [Matrix.mul_assoc]
    _ = (h_det_one : int_2x2_matrix) * ((h_intro_104 : int_2x2_matrix) * ((theta_function_properties_trace_identities_and_valuation_bounds : int_2x2_matrix) * digit_weighted_with_piecewise_gamma N * (index_type_c : int_2x2_matrix) * (T' : int_2x2_matrix))) * (h_det_one_sl2 : int_2x2_matrix) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

namespace abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

theorem negative_discriminant_for_upper_half_plane_root {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have hasFDeriv_im_of_hasDerivAt : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [hasFDeriv_im_of_hasDerivAt]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem quadratic_root_matrix_properties_sl2z_matrix_mobius_j_invariant : abc_analytic_foundation.J.quadratic_root_matrix_properties_hecke_relation_j_invariant := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := negative_discriminant_for_upper_half_plane_root hτ ha hq
  have differentiability_of_matrix_determinant := j_det_formula a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (quadratic_root_matrix a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (quadratic_root_matrix a b c κ).det ∧
      (quadratic_root_matrix a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, differentiability_of_matrix_determinant]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [quadratic_root_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have h_val_bound_10 := hd 0 0; have height_zero_one_bound_2 := hd 0 1; have eval_sum_result := hd 1 0; have hd_one_one := hd 1 1
    simp only [quadratic_root_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h_val_bound_10 height_zero_one_bound_2 eval_sum_result hd_one_one
    refine hprim d eval_sum_result ?_ (dvd_neg.mp height_zero_one_bound_2)
    have := dvd_sub hd_one_one h_val_bound_10; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (quadratic_root_matrix a b c κ).det * 4)

end abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

namespace abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

open UpperHalfPlane
open scoped MatrixGroups

theorem mobius_transcomposition {g h : int_2x2_matrix} {z w u : ℂ} (h1 : mobius_fixed_point g z w) (h2 : mobius_fixed_point h w u) : mobius_fixed_point (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem nonvanishing_denominator_for_upper_half_plane {g : int_2x2_matrix} {z : ℂ} (hz : 0 < z.im) (differentiability_of_matrix_determinant : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at differentiability_of_matrix_determinant; simp at differentiability_of_matrix_determinant

theorem positive_det_nonzero_entry {g : int_2x2_matrix} {z w : ℂ} (hz : 0 < z.im) (h : mobius_fixed_point g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := nonvanishing_denominator_for_upper_half_plane hz h.1.ne'

theorem mobius_image_unique {g : int_2x2_matrix} {z w w' : ℂ} (hz : 0 < z.im) (h : mobius_fixed_point g z w) (h' : mobius_fixed_point g z w') :
    w = w' := by
  have hd := positive_det_nonzero_entry hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem sl2z_mobius_action (γ : SL(2, ℤ)) (τ : ℍ) : mobius_fixed_point (γ : int_2x2_matrix) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : int_2x2_matrix) 1 0 : ℂ) * τ + ((γ : int_2x2_matrix) 1 1 : ℂ) ≠ 0 :=
    nonvanishing_denominator_for_upper_half_plane τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem scaling_mobius_relation (N : ℕ) (hN : 0 < N) (τ : ℂ) : mobius_fixed_point (digit_weighted_with_piecewise_gamma N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [j_det_eq_N]; exact_mod_cast hN, ?_⟩
  simp [digit_weighted_with_piecewise_gamma]

theorem j_invariant_eq_on_subtype {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) : upper_half_part z = j_invariant_abc_analytic_foundation ⟨z, hz⟩ := by
  unfold upper_half_part; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem j_invariant_sl2z_invariant (γ : SL(2, ℤ)) (τ : ℍ) : j_invariant_abc_analytic_foundation (γ • τ) = j_invariant_abc_analytic_foundation τ := (cusp_form_discriminant_decay.discriminant_sl2_transformation_cusp_form_discriminant_decay γ τ).1

theorem unit_determinant_one {g : int_2x2_matrix} (h : unit_coefficient_in_valuation_ring g) : matrix_content g = 1 := by
  have hd : ∀ i j, (matrix_content g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem j_invariant_well_defined_sl2z_matrix_mobius_j_invariant : abc_analytic_foundation.J.relation_from_matrix_action := by
  intro g z w hz hM
  set c0 := matrix_content g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have c0_pos_2 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set g_at_base : int_2x2_matrix := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * g_at_base i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have differentiability_of_matrix_determinant : g.det = (c0 : ℤ) ^ 2 * g_at_base.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have c0_ne_zero : (c0 : ℤ) ≠ 0 := by exact_mod_cast c0_pos_2.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = g_at_base.det := by
    rw [differentiability_of_matrix_determinant, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 c0_ne_zero)]
  have hpos : 0 < g_at_base.det := by
    have := hM.1; rw [differentiability_of_matrix_determinant] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : unit_coefficient_in_valuation_ring g_at_base := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold matrix_content
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd c0_pos_2 h2
      have transition_matrix_existence : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero transition_matrix_existence]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have omega1_relation : mobius_fixed_point g_at_base z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast c0_pos_2.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.factorization_via_sl2_and_diagonal g_at_base hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < g_at_base.det.toNat := by omega
  set τ' : ℍ := ⟨(g_at_base.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : mobius_fixed_point (γ : int_2x2_matrix) z τ := sl2z_mobius_action γ ⟨z, hz⟩
  have h2 : mobius_fixed_point (digit_weighted_with_piecewise_gamma g_at_base.det) (τ : ℂ) τ' := by
    have := scaling_mobius_relation _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := mobius_transcomposition (mobius_transcomposition h1 h2) (sl2z_mobius_action γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := mobius_image_unique hz omega1_relation h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [j_invariant_eq_on_subtype hz, j_invariant_sl2z_invariant]
  · rw [hw, j_invariant_coeq, j_invariant_sl2z_invariant]

end abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

namespace abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

open UpperHalfPlane
open scoped MatrixGroups

theorem quadratic_form_N_positive {N : ℕ} {x y : ℂ} (h : j_related_by_hecke N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (abc_analytic_foundation.no_hecke_zero x y)
  · exact h0

theorem mobius_inverse_action (γ : SL(2, ℤ)) (τ : ℍ) : mobius_fixed_point ((γ⁻¹ : SL(2, ℤ)) : int_2x2_matrix) ((γ • τ : ℍ) : ℂ) τ := by
  have := sl2z_mobius_action γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem j_invariant_main_result (norm_bound_4 : abc_analytic_foundation.P.j_invariant_fundamental_domain) : abc_analytic_foundation.J.matrix_existence_from_relation := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := quadratic_form_N_positive ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨h_gamma_lt, h1⟩ := norm_bound_4 τ ⟨z, hz⟩ (by rw [← hx, j_invariant_eq_on_subtype hz])
  obtain ⟨h_intro_104, h2⟩ := norm_bound_4 τ' ⟨w, hw⟩ (by rw [← hy, j_invariant_eq_on_subtype hw])
  refine ⟨(h_intro_104 : int_2x2_matrix) * (digit_weighted_with_piecewise_gamma N * ((h_gamma_lt⁻¹ : SL(2, ℤ)) : int_2x2_matrix)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact sl2_right_mult_preserves_property _ (sl2_left_mult_preserves_property _ (elementary_matrix_has_property _))
  · rw [Matrix.det_mul, Matrix.det_mul, h_intro_104.prop, (h_gamma_lt⁻¹).prop, j_det_eq_N]; ring
  · have a1 := mobius_inverse_action h_gamma_lt τ
    rw [← h1] at a1
    have a2 := scaling_mobius_relation N hN τ; rw [← hτ'] at a2
    have a3 := sl2z_mobius_action h_intro_104 τ'; rw [← h2] at a3
    exact mobius_transcomposition (mobius_transcomposition a1 a2) a3

theorem hecke_relation_symmetry : abc_analytic_foundation.J.relation_symmetry_hecke_relation_j_invariant := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := quadratic_form_N_positive ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, j_invariant_sl2z_invariant]
  · rw [hx, j_invariant_sl2z_invariant]

theorem j_invariant_consequence (norm_bound_4 : abc_analytic_foundation.P.j_invariant_fundamental_domain) : abc_analytic_foundation.J.relation_transitivity_hecke_relation_j_invariant := by
  intro N M x y w ⟨τ, sc_inv_lam_pow_le_one, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := quadratic_form_N_positive ⟨τ, sc_inv_lam_pow_le_one, h1, hx, hy⟩
  have hM := quadratic_form_N_positive ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := norm_bound_4 sc_inv_lam_pow_le_one σ (by rw [← hy, ← hy'])
  have a1 := scaling_mobius_relation N hN τ; rw [← h1] at a1
  have a2 := sl2z_mobius_action γ sc_inv_lam_pow_le_one; rw [← hγ] at a2
  have a3 := scaling_mobius_relation M hM σ; rw [← h2] at a3
  have := j_invariant_well_defined_sl2z_matrix_mobius_j_invariant _ _ _ τ.im_pos (mobius_transcomposition (mobius_transcomposition a1 a2) a3)
  rw [j_invariant_coeq, j_invariant_coeq, ← hx, ← hw] at this
  exact ⟨_, this⟩

def gowers_sphere_energy_bounds (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem quadratic_integer_preserved_under_mobius {g : int_2x2_matrix} {σ τ : ℂ} (hτ : 0 < τ.im) (h : mobius_fixed_point g σ τ) (hq : gowers_sphere_energy_bounds σ) : gowers_sphere_energy_bounds τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have differentiability_of_matrix_determinant : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have i_two_ge_one := congrArg Complex.im hE; simp at i_two_ge_one
  have hB : B = 0 := by
    rcases i_two_ge_one with i_two_ge_one | i_two_ge_one
    · exact_mod_cast i_two_ge_one
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at differentiability_of_matrix_determinant
  have h0 : g.det ^ 2 * a = 0 := by simpa using differentiability_of_matrix_determinant
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem j_invariant_characterization (x : ℂ) : j_invariant_of_algebraic_tau x ↔ ∃ τ : ℍ, gowers_sphere_energy_bounds τ ∧ x = j_invariant_abc_analytic_foundation τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem quadratic_integer_transfer_by_j_invariant (norm_bound_4 : abc_analytic_foundation.P.j_invariant_fundamental_domain) {σ τ : ℍ} (h : j_invariant_abc_analytic_foundation σ = j_invariant_abc_analytic_foundation τ) (hq : gowers_sphere_energy_bounds σ) : gowers_sphere_energy_bounds τ := by
  obtain ⟨γ, hγ⟩ := norm_bound_4 σ τ h
  have := sl2z_mobius_action γ σ; rw [← hγ] at this
  exact quadratic_integer_preserved_under_mobius τ.im_pos this hq

theorem hecke_relation_preserves_algebraic_conjugacy_sl2z_matrix_mobius_j_invariant (norm_bound_4 : abc_analytic_foundation.P.j_invariant_fundamental_domain) : abc_analytic_foundation.J.relation_preserves_property_hecke_relation_j_invariant := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := quadratic_form_N_positive ⟨τ, τ', hτ', hx, hy⟩
  rw [j_invariant_characterization, j_invariant_characterization]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have q_bracket_bound := quadratic_integer_transfer_by_j_invariant norm_bound_4 (hσ.symm.trans hx) hq
    have a1 := scaling_mobius_relation N hN τ; rw [← hτ'] at a1
    exact ⟨τ', quadratic_integer_preserved_under_mobius τ'.im_pos a1 q_bracket_bound, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have q_bracket_bound := quadratic_integer_transfer_by_j_invariant norm_bound_4 (hσ.symm.trans hy) hq
    have a1 : mobius_fixed_point (!![1, 0; 0, (N : ℤ)] : int_2x2_matrix) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, quadratic_integer_preserved_under_mobius τ.im_pos a1 q_bracket_bound, hx⟩

end abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

namespace abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

open UpperHalfPlane
open scoped MatrixGroups

theorem natAbs_mul_dvd_isUnit {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have transition_matrix_existence : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero transition_matrix_existence]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem primitive_factorization_exists {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact natAbs_mul_dvd_isUnit hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem j_invariant_property_transfer (norm_bound_4 : abc_analytic_foundation.P.j_invariant_fundamental_domain) : abc_analytic_foundation.J.j_condition_lattice_pair_exists := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := primitive_factorization_exists (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := quadratic_root_matrix_properties_sl2z_matrix_mobius_j_invariant τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := j_invariant_well_defined_sl2z_matrix_mobius_j_invariant _ _ _ τ.im_pos h1
    rw [unit_determinant_one h2, Nat.cast_one, one_pow, Int.ediv_one, j_invariant_coeq, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((quadratic_root_matrix a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have reduction_coordinate_height_dichotomy : (2 : ℤ) ≤ (quadratic_root_matrix a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := norm_bound_4 τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := scaling_mobius_relation N hN τ; rw [← hτ'] at a1
    have a2 := sl2z_mobius_action γ τ'; rw [← hγ] at a2
    have a3 := mobius_transcomposition a1 a2
    have hP : unit_coefficient_in_valuation_ring ((γ : int_2x2_matrix) * digit_weighted_with_piecewise_gamma N) := sl2_left_mult_preserves_property _ (elementary_matrix_has_property _)
    have differentiability_of_matrix_determinant : ((γ : int_2x2_matrix) * digit_weighted_with_piecewise_gamma N).det = N := by rw [Matrix.det_mul, γ.prop, j_det_eq_N, one_mul]
    set hm := (γ : int_2x2_matrix) * digit_weighted_with_piecewise_gamma N
    have e := a3.2
    rw [j_invariant_characterization]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have i_two_ge_one := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at i_two_ge_one
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp i_two_ge_one with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at differentiability_of_matrix_determinant
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at differentiability_of_matrix_determinant <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem one_tau_linear_independent {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem period_pair_invariant_well_defined_on_lattice {L L' : PeriodPair} (h : L.lattice = L'.lattice) : abc_analytic_foundation.P.left_mul_is_lie_hom L = abc_analytic_foundation.P.left_mul_is_lie_hom L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold abc_analytic_foundation.P.left_mul_is_lie_hom PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem butterfly_scaling_monotone (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem period_pair_first_nonzero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem period_pair_ratio_im_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (period_pair_first_nonzero L)]; simp)
  norm_num at this

theorem j_invariant_lattice_condition_transfer (b_norm_bound : abc_analytic_foundation.P.j_invariant_lattice_correspondence) : abc_analytic_foundation.J.j_condition_period_pair_scaling := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, one_tau_linear_independent τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [b_norm_bound.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, j_invariant_coeq, hx]
    · rintro ⟨n, hn⟩
      have i_two_ge_one := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at i_two_ge_one
      rcases mul_eq_zero.mp i_two_ge_one.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', h_det_bound, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        abc_analytic_foundation.P.left_mul_is_lie_hom L' = abc_analytic_foundation.P.left_mul_is_lie_hom L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, g_inverse_lipschitz⟩ := butterfly_scaling_monotone L
        refine ⟨L', g_inverse_lipschitz, period_pair_invariant_well_defined_on_lattice g_inverse_lipschitz, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => period_pair_ratio_im_ne_zero L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (period_pair_ratio_im_ne_zero L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := period_pair_first_nonzero L'
    have omega2_eq : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (h_det_bound ▸ L'.ω₁_mem_lattice); rw [← h_det_bound] at m1
    have double_poly_map := hmul _ (h_det_bound ▸ L'.ω₂_mem_lattice); rw [← h_det_bound] at double_poly_map
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp double_poly_map
    set τ := L'.ω₂ / L'.ω₁
    rw [omega2_eq] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, b_norm_bound.1 L' hpos]; rfl

end abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant

namespace abc_analytic_foundation.J

theorem smith_normal_form_main_result_a : smith_normal_form_decomposition := sl2z_matrix_mobius_j_invariant.factorization_via_sl2_and_diagonal
theorem smith_normal_form_main_result_b : relation_from_matrix_action := sl2z_matrix_mobius_j_invariant.j_invariant_well_defined_sl2z_matrix_mobius_j_invariant
theorem smith_normal_form_main_result_c : matrix_existence_from_relation := sl2z_matrix_mobius_j_invariant.j_invariant_main_result j_invariant_fundamental_domain_alt
theorem smith_normal_form_main_result_d : matrix_relation_conjecture := ⟨smith_normal_form_main_result_b, smith_normal_form_main_result_c⟩
theorem smith_normal_form_main_result_e : relation_symmetry_hecke_relation_j_invariant := sl2z_matrix_mobius_j_invariant.hecke_relation_symmetry
theorem hecke_relation_transitivity : relation_transitivity_hecke_relation_j_invariant := sl2z_matrix_mobius_j_invariant.j_invariant_consequence j_invariant_fundamental_domain_alt
theorem hecke_relation_preserves_algebraic_conjugacy_hecke_relation_j_invariant : relation_preserves_property_hecke_relation_j_invariant := sl2z_matrix_mobius_j_invariant.hecke_relation_preserves_algebraic_conjugacy_sl2z_matrix_mobius_j_invariant j_invariant_fundamental_domain_alt
theorem hecke_relation_axioms_hold : relation_axioms := ⟨smith_normal_form_main_result_e, hecke_relation_transitivity, hecke_relation_preserves_algebraic_conjugacy_hecke_relation_j_invariant⟩
theorem quadratic_root_matrix_properties_hold : quadratic_root_matrix_properties_hecke_relation_j_invariant := sl2z_matrix_mobius_j_invariant.quadratic_root_matrix_properties_sl2z_matrix_mobius_j_invariant
theorem lattice_pair_existence_for_algebraic_conjugates : j_condition_lattice_pair_exists := sl2z_matrix_mobius_j_invariant.j_invariant_property_transfer j_invariant_fundamental_domain_alt
theorem period_pair_scaling_characterization : j_condition_period_pair_scaling := sl2z_matrix_mobius_j_invariant.j_invariant_lattice_condition_transfer j_invariant_lattice_correspondence_alt
theorem combined_hecke_conditions_hold : j_combined_conditions := ⟨quadratic_root_matrix_properties_hold, lattice_pair_existence_for_algebraic_conjugates, period_pair_scaling_characterization⟩
theorem j_extended_combined_conditions_holds : j_extended_combined_conditions := ⟨smith_normal_form_main_result_a, smith_normal_form_main_result_d, hecke_relation_axioms_hold, combined_hecke_conditions_hold⟩

end abc_analytic_foundation.J
