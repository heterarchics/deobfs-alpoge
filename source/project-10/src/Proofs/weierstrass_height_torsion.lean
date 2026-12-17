module

public import Proofs.lseries_height_regulator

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

theorem main_conclusion_implication_chain : main_conclusion_implication_valuation_height_bounds_5 := by
  intro delta_mul_integral hCoeff term_fedysb h_main_bound h_discriminant_bound h_transfer_property intro_hyp_2 field_ext_intro r k δ hδ
  obtain ⟨C₁, hC₁⟩ := h_main_bound r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_discriminant_bound (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, nd_coeff_result⟩ := field_ext_intro k
  obtain ⟨N₀, hN₀⟩ := intro_hyp_2
  obtain ⟨_, _, hSM⟩ := h_transfer_property
  have weight_bound : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro W L M f G θ h_sequence_prop hG hθ P hP
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, -, hM, hf⟩ := h_sequence_prop
  have hE := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have commute_bound := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := term_fedysb W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ exists_orthogonal_nilpotent_element
  have hT : torsion_cardinality (W.baseChange ℚ) ≤ N₀ := torsion_bound_by_finset_card _ e N₀ (hN₀ A B hdisc)
  have sym_implies := (hC₂ W hΔ exists_orthogonal_nilpotent_element).1
  have hR := nd_coeff_result W hΔ exists_orthogonal_nilpotent_element P hP
  have nonvanishing_log_representation := log_height_positive W hΔ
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
  have hp1 : 0 < (M : ℝ) ^ (θ + δ / 2) := Real.rpow_pos_of_pos m_pos_x _
  have h_is_symm : c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) :=
    (mul_le_mul_of_nonneg_left house_pow_le_pow_house hc₂.le).trans sym_implies
  have hR' : c₃ ≤ height_pairing_determinant (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ nonvanishing_log_representation
    nlinarith
  have hA : c₂ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) := by
    calc c₂ * (M : ℝ) ^ (θ + δ / 2)
        = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
            (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [show (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
              (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) = (M : ℝ) ^ (θ + δ / 2) * c₂ *
              ((M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2))) by ring, hinv]
          ring
      _ ≤ _ := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left h_is_symm (by positivity)
  have v_le_bound_expr : c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
        height_pairing_determinant (W.baseChange ℚ) P := by
    have nonneg_product : 0 ≤ c₂ * (M : ℝ) ^ (θ + δ / 2) := by positivity
    calc c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) = (c₂ * (M : ℝ) ^ (θ + δ / 2)) * c₃ := by ring
      _ ≤ _ := mul_le_mul hA hR' hc₃.le (nonneg_product.trans hA)
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans
      (commute_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1.le))
  have h2 : (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have h_binom_double_le : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg weight_bound hp1.le)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2)) := by
        rw [div_mul_eq_mul_div, eq_div_iff h_binom_double_le.ne']
        ring
    _ ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * ((M : ℝ) ^ (1 / 2 + θ + δ) *
          real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P) :=
        mul_le_mul_of_nonneg_left v_le_bound_expr (div_nonneg (mul_nonneg weight_bound (sq_nonneg _)) h_binom_double_le.le)
    _ = _ := by ring

end valuation_height_bounds_4
