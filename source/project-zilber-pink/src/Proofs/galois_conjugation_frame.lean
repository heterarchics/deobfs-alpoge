import Mathlib
import Proofs.elliptic_curve_frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.galois_conjugation_frame_maps

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def frame_is_additive_galois_conjugation_frame_maps : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : triplet_structure W), fr.scaled_y0 (P + Q) = fr.scaled_y0 P + fr.scaled_y0 Q

variable {K : Type} [Field K] [CharZero K]

local notation "positive_valuation_set" => AlgebraicClosure K

theorem map_lattice_compat {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) :
    (augmented_label l).toAffine.map (σ : positive_valuation_set →+* positive_valuation_set) = augmented_label l := by
  ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, hl]

theorem nonsingularity_preserved_under_galois {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) (x y : positive_valuation_set) :
    (augmented_label l).toAffine.Nonsingular (σ x) (σ y) ↔ (augmented_label l).toAffine.Nonsingular x y := by
  have := map_nonsingular (augmented_label l).toAffine (f := (σ : positive_valuation_set →+* positive_valuation_set)) σ.injective x y
  rw [map_lattice_compat σ hl] at this
  exact this

def conj {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) :
    (augmented_label l).toAffine.Point → (augmented_label l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((nonsingularity_preserved_under_galois σ hl x y).2 h)

theorem conj_zero_is_zero {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem galois_symm_fixes_line {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem conj_symm_conj_is_id {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) (Q : (augmented_label l).toAffine.Point) :
    conj σ hl (conj σ.symm (galois_symm_fixes_line σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem conj_conj_symm_is_id {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) (Q : (augmented_label l).toAffine.Point) :
    conj σ.symm (galois_symm_fixes_line σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem conj_commutes_with_coordinate {l : positive_valuation_set} (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (hl : σ l = l) (Q : (augmented_label l).toAffine.Point) :
    witt_index_inr_inr_inr_inl (conj σ hl Q) = σ (witt_index_inr_inr_inr_inl Q) := by
  cases Q with
  | zero => simp [conj, witt_index_inr_inr_inr_inl]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem frame_lambda_fixed_by_galois (fr : Frame W) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem frame_nonzero (fr : Frame W) : fr.alternating_bilinear_form_siegel_parabolic_covering ≠ 0 := by
  intro h
  have eval_sum_result : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj eval_sum_result) (by decide)

theorem section_value_nonzero (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact frame_nonzero fr (by rw [Frame.alternating_bilinear_form_siegel_parabolic_covering, ← this]; ring)

theorem frame_automorphism_s_sign (fr : Frame W) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem frame_X_commutes_with_aut (fr : Frame W) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) (x : positive_valuation_set) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.alternating_bilinear_form_siegel_parabolic_covering, map_div₀, he]

theorem frame_Y_commutes_with_aut_positive (fr : Frame W) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : positive_valuation_set) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.alternating_bilinear_form_siegel_parabolic_covering, map_div₀, map_ofNat, he, hs]

theorem frame_Y_commutes_with_aut_negative (fr : Frame W) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : positive_valuation_set) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.alternating_bilinear_form_siegel_parabolic_covering = fr.alternating_bilinear_form_siegel_parabolic_covering := by simp [Frame.alternating_bilinear_form_siegel_parabolic_covering, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem nonsingular_preserved_under_aut (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (x y : positive_valuation_set) (h : (W.toAffine⁄positive_valuation_set).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄positive_valuation_set).Nonsingular (σ x) (σ y), p_adic_main_theorem W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : positive_valuation_set →ₐ[K] positive_valuation_set) h⟩

theorem nonsingular_neg_iff (l : positive_valuation_set) (a b : positive_valuation_set) :
    (augmented_label l).toAffine.Nonsingular a (-b) ↔ (augmented_label l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, augmented_label]

theorem conj_frame_map_up_to_sign (fr : Frame W) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) (R : triplet_structure W) :
    conj σ (frame_lambda_fixed_by_galois fr σ he) (fr.scaled_y0 R) = fr.scaled_y0 (p_adic_main_theorem W σ R) ∨
      conj σ (frame_lambda_fixed_by_galois fr σ he) (fr.scaled_y0 R) = -fr.scaled_y0 (p_adic_main_theorem W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.scaled_y0 0) = fr.scaled_y0 (p_adic_main_theorem W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := nonsingular_preserved_under_aut σ x y h
    rw [hg]
    rcases frame_automorphism_s_sign fr σ he with hs | hs
    · left
      simp only [Frame.scaled_y0]
      by_cases hN : (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (augmented_label fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← frame_X_commutes_with_aut fr σ he, ← frame_Y_commutes_with_aut_positive fr σ he hs]
          exact (nonsingularity_preserved_under_galois σ (frame_lambda_fixed_by_galois fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, frame_X_commutes_with_aut fr σ he, frame_Y_commutes_with_aut_positive fr σ he hs]
      · have hN' : ¬ (augmented_label fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← frame_X_commutes_with_aut fr σ he, ← frame_Y_commutes_with_aut_positive fr σ he hs, nonsingularity_preserved_under_galois σ (frame_lambda_fixed_by_galois fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.scaled_y0]
      by_cases hN : (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (augmented_label fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (nonsingularity_preserved_under_galois σ (frame_lambda_fixed_by_galois fr σ he) _ _).2 hN
          rw [frame_X_commutes_with_aut fr σ he, frame_Y_commutes_with_aut_negative fr σ he hs] at this
          exact (nonsingular_neg_iff _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, frame_X_commutes_with_aut fr σ he, frame_Y_commutes_with_aut_negative fr σ he hs, negY, augmented_label]
      · have hN' : ¬ (augmented_label fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← nonsingularity_preserved_under_galois σ (frame_lambda_fixed_by_galois fr σ he), frame_X_commutes_with_aut fr σ he, frame_Y_commutes_with_aut_negative fr σ he hs]
          exact (nonsingular_neg_iff _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem conj_preserves_torsion_level_set (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) (fr : Frame W) (k : ℤ) (R : triplet_structure W) : fr.scaled_y0 (k • R) = k • fr.scaled_y0 R :=
  map_zsmul (AddMonoidHom.mk' fr.scaled_y0 (bound_add_diophantine_approximation_bounds_7 K W fr)) k R

theorem conj_bijection_on_torsion_level_set (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : triplet_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) (n : ℕ)
    (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (frame_lambda_fixed_by_galois fr σ he)) (nonzero_points_set fr.lam (fr.differential_matrix_data N T n))
      (nonzero_points_set fr.lam (fr.differential_matrix_data N T n)) := by
  intro Q hQ
  obtain ⟨h_coeff_zero_eq, h_log_height_nonneg_2⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h_coeff_zero_eq
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : p_adic_main_theorem W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← conj_preserves_torsion_level_set bound_add_diophantine_approximation_bounds_7 fr k]
    rcases conj_frame_map_up_to_sign fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, conj_preserves_torsion_level_set bound_add_diophantine_approximation_bounds_7 fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, conj_preserves_torsion_level_set bound_add_diophantine_approximation_bounds_7 fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply h_log_height_nonneg_2
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← conj_conj_symm_is_id σ (frame_lambda_fixed_by_galois fr σ he) Q, h0]
    rfl

theorem torsion_level_set_finite (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : triplet_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) (n : ℕ)
    (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (frame_lambda_fixed_by_galois fr σ he)) (nonzero_points_set fr.lam (fr.differential_matrix_data N T n))
      (nonzero_points_set fr.lam (fr.differential_matrix_data N T n)) := by
  have coroot_commutes_with_other_e : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨conj_bijection_on_torsion_level_set bound_add_diophantine_approximation_bounds_7 hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← conj_conj_symm_is_id σ (frame_lambda_fixed_by_galois fr σ he) a, hab, conj_conj_symm_is_id]
  · exact ⟨conj σ.symm (galois_symm_fixes_line σ (frame_lambda_fixed_by_galois fr σ he)) Q, conj_bijection_on_torsion_level_set bound_add_diophantine_approximation_bounds_7 hS fr n σ.symm coroot_commutes_with_other_e hQ,
      conj_symm_conj_is_id σ (frame_lambda_fixed_by_galois fr σ he) Q⟩

theorem torsion_poly_coeff_fixed_by_aut (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : triplet_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (nonzero_points_set fr.lam (fr.differential_matrix_data N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← conj_preserves_torsion_level_set bound_add_diophantine_approximation_bounds_7 fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem frame_coefficients_fixed_by_galois (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : triplet_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((is_clearable_by_scaling fr.lam (fr.differential_matrix_data N T n)).coeff i) = (is_clearable_by_scaling fr.lam (fr.differential_matrix_data N T n)).coeff i := by
  have is_unit_preserved_under_ring_map : (is_clearable_by_scaling fr.lam (fr.differential_matrix_data N T n)).map (σ : positive_valuation_set →+* positive_valuation_set) = is_clearable_by_scaling fr.lam (fr.differential_matrix_data N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : positive_valuation_set ≃+* positive_valuation_set)).toMulEquiv
      (fun Q => X - C (witt_index_inr_inr_inr_inl Q)) (torsion_poly_coeff_fixed_by_aut bound_add_diophantine_approximation_bounds_7 hS fr hn)
    show (Polynomial.mapEquiv (σ : positive_valuation_set ≃+* positive_valuation_set)).toMulEquiv
        (∏ᶠ Q ∈ nonzero_points_set fr.lam (fr.differential_matrix_data N T n), (X - C (witt_index_inr_inr_inr_inl Q))) =
      ∏ᶠ Q ∈ nonzero_points_set fr.lam (fr.differential_matrix_data N T n), (X - C (witt_index_inr_inr_inr_inl Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (frame_lambda_fixed_by_galois fr σ he)) (torsion_level_set_finite bound_add_diophantine_approximation_bounds_7 hS fr n σ he)
    intro Q _
    simp [conj_commutes_with_coordinate]
  have := congrArg (fun p => p.coeff i) is_unit_preserved_under_ring_map
  simpa [Polynomial.coeff_map] using this

end Main

theorem frame_map_is_linear (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) : frame_coefficients_in_module := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (peirce_condition W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact frame_coefficients_fixed_by_galois bound_add_diophantine_approximation_bounds_7 hS fr hn σ (fun j => hσ _ (fr.e_image_in_sigma_algebra j)) i

end

end elliptic_torsion_conjecture.F.galois_conjugation_frame_maps
