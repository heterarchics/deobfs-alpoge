module

public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open Real

private theorem log_height_positive (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have abs_disc_ge_one : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_det_norm_lower_bound : (864 : ℝ) ≤ curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private theorem torsion_bound_by_finset_card (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ elliptic_curve_points_type A B) (N : ℕ)
    (hN : ∀ s : Finset (elliptic_curve_points_type A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    torsion_cardinality W ≤ N := by
  unfold torsion_cardinality
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private theorem reciprocal_odd_plus_one_identity (n : ℕ) :
    1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
  push_cast
  field_simp
  ring

theorem derivative_bound_from_components_main : derivative_bound_from_components := by
  intro C P R s t delta_mul_integral hCoeff term_fedysb h_main_bound h_discriminant_bound h_transfer_property intro_hyp_2 field_ext_intro r k n W L M f G θ
    h_sequence_prop hG hθ Q hQ
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, -, hM, hf⟩ := h_sequence_prop
  have hE := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have commute_bound := h_main_bound r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := term_fedysb W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := h_transfer_property W hΔ exists_orthogonal_nilpotent_element
  have hT : torsion_cardinality (W.baseChange ℚ) ≤ t := torsion_bound_by_finset_card _ e t (intro_hyp_2 A B hdisc)
  have sym_implies := (h_discriminant_bound (2 * n + 1) W hΔ exists_orthogonal_nilpotent_element).1
  have hR := field_ext_intro k W hΔ exists_orthogonal_nilpotent_element Q hQ
  have nonvanishing_log_representation := log_height_positive W hΔ
  rw [reciprocal_odd_plus_one_identity] at commute_bound sym_implies
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have h_delta_nonneg : 0 ≤ δ := by rw [hδ]; positivity
  have omega1_relation : 0 < M := hM
  have m_pos_x : (0 : ℝ) < M := by exact_mod_cast omega1_relation
  have h_pos_n : (0 : ℝ) < curve_radical_bound W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd omega1_relation
  have hNM : (curve_radical_bound W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd omega1_relation hdvd
  have house_pow_le_pow_house : (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 2)) :=
    Real.rpow_le_rpow_of_nonpos h_pos_n hNM (by linarith)
  have hsplit :
      (M : ℝ) ^ (1 / 2 + θ + δ) = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) := by
    rw [← Real.rpow_add m_pos_x]
    congr 1
    ring
  have hinv : (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) = 1 := by
    rw [← Real.rpow_add m_pos_x, add_neg_cancel, Real.rpow_zero]
  have witt_map_in_graded_ideal : 1 ≤ (P (2 * n + 1) : ℝ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
      (M : ℝ) ^ (1 / 2 + δ / 2) := by
    calc (1 : ℝ) = (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) := hinv.symm
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 2) *
            ((P (2 * n + 1) : ℝ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ))) :=
          mul_le_mul_of_nonneg_left (house_pow_le_pow_house.trans sym_implies) (by positivity)
      _ = _ := by ring
  have hR1 : 1 ≤ (R k : ℝ) * height_pairing_determinant (W.baseChange ℚ) Q := (one_le_pow₀ nonvanishing_log_representation).trans hR
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤
      (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans commute_bound
  have h2 : (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
            (M : ℝ) ^ (1 / 2 + δ / 2)) * ((R k : ℝ) * height_pairing_determinant (W.baseChange ℚ) Q)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le witt_map_in_graded_ideal hR1)
    _ = _ := by
        rw [hsplit]
        unfold sieve_error_term_def
        push_cast
        ring

end valuation_height_bounds_4
