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
    (P Q : valuation_ring_structure W), fr.frame_point_map (P + Q) = fr.frame_point_map P + fr.frame_point_map Q

variable {K : Type} [Field K] [CharZero K]

local notation "alg_closure" => AlgebraicClosure K

theorem map_lattice_compat {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) :
    (augmented_label l).toAffine.map (σ : alg_closure →+* alg_closure) = augmented_label l := by
  ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, hl]

theorem nonsingularity_preserved_under_galois {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) (x y : alg_closure) :
    (augmented_label l).toAffine.Nonsingular (σ x) (σ y) ↔ (augmented_label l).toAffine.Nonsingular x y := by
  have := map_nonsingular (augmented_label l).toAffine (f := (σ : alg_closure →+* alg_closure)) σ.injective x y
  rw [map_lattice_compat σ hl] at this
  exact this

def conj {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) :
    (augmented_label l).toAffine.Point → (augmented_label l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((nonsingularity_preserved_under_galois σ hl x y).2 h)

theorem conj_zero_is_zero {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem galois_symm_fixes_line {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem conj_symm_conj_is_id {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) (Q : (augmented_label l).toAffine.Point) :
    conj σ hl (conj σ.symm (galois_symm_fixes_line σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem conj_conj_symm_is_id {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) (Q : (augmented_label l).toAffine.Point) :
    conj σ.symm (galois_symm_fixes_line σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem conj_commutes_with_coordinate {l : alg_closure} (σ : alg_closure ≃ₐ[K] alg_closure) (hl : σ l = l) (Q : (augmented_label l).toAffine.Point) :
    X_sub_C_ne_zero_2 (conj σ hl Q) = σ (X_sub_C_ne_zero_2 Q) := by
  cases Q with
  | zero => simp [conj, X_sub_C_ne_zero_2]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem frame_lambda_fixed_by_galois (fr : Frame W) (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem frame_nonzero (fr : Frame W) : fr.frame_delta ≠ 0 := by
  intro h
  have eval_sum_result : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj eval_sum_result) (by decide)

theorem s_nonzero (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact frame_nonzero fr (by rw [Frame.frame_delta, ← this]; ring)

theorem frame_automorphism_s_sign (fr : Frame W) (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem frame_X_commutes_with_aut (fr : Frame W) (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i) (x : alg_closure) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.frame_delta, map_div₀, he]

theorem frame_Y_commutes_with_aut_positive (fr : Frame W) (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : alg_closure) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.frame_delta, map_div₀, map_ofNat, he, hs]

theorem frame_Y_commutes_with_aut_negative (fr : Frame W) (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : alg_closure) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.frame_delta = fr.frame_delta := by simp [Frame.frame_delta, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem nonsingular_preserved_under_aut (σ : alg_closure ≃ₐ[K] alg_closure) (x y : alg_closure) (h : (W.toAffine⁄alg_closure).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄alg_closure).Nonsingular (σ x) (σ y), gal_action_on_points W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : alg_closure →ₐ[K] alg_closure) h⟩

theorem nonsingular_neg_iff (l : alg_closure) (a b : alg_closure) :
    (augmented_label l).toAffine.Nonsingular a (-b) ↔ (augmented_label l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, augmented_label]

theorem conj_frame_map_up_to_sign (fr : Frame W) (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i) (R : valuation_ring_structure W) :
    conj σ (frame_lambda_fixed_by_galois fr σ he) (fr.frame_point_map R) = fr.frame_point_map (gal_action_on_points W σ R) ∨
      conj σ (frame_lambda_fixed_by_galois fr σ he) (fr.frame_point_map R) = -fr.frame_point_map (gal_action_on_points W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.frame_point_map 0) = fr.frame_point_map (gal_action_on_points W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := nonsingular_preserved_under_aut σ x y h
    rw [hg]
    rcases frame_automorphism_s_sign fr σ he with hs | hs
    · left
      simp only [Frame.frame_point_map]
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
      simp only [Frame.frame_point_map]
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

theorem conj_preserves_torsion_level_set (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) (fr : Frame W) (k : ℤ) (R : valuation_ring_structure W) : fr.frame_point_map (k • R) = k • fr.frame_point_map R :=
  map_zsmul (AddMonoidHom.mk' fr.frame_point_map (bound_add_diophantine_approximation_bounds_7 K W fr)) k R

theorem conj_bijection_on_torsion_level_set (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : valuation_ring_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) (n : ℕ)
    (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (frame_lambda_fixed_by_galois fr σ he)) (nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n))
      (nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n)) := by
  intro Q hQ
  obtain ⟨h_coeff_zero_eq, h_log_height_nonneg_2⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h_coeff_zero_eq
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : gal_action_on_points W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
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

theorem torsion_level_set_finite (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : valuation_ring_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) (n : ℕ)
    (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (frame_lambda_fixed_by_galois fr σ he)) (nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n))
      (nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n)) := by
  have coroot_commutes_with_other_e : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨conj_bijection_on_torsion_level_set bound_add_diophantine_approximation_bounds_7 hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← conj_conj_symm_is_id σ (frame_lambda_fixed_by_galois fr σ he) a, hab, conj_conj_symm_is_id]
  · exact ⟨conj σ.symm (galois_symm_fixes_line σ (frame_lambda_fixed_by_galois fr σ he)) Q, conj_bijection_on_torsion_level_set bound_add_diophantine_approximation_bounds_7 hS fr n σ.symm coroot_commutes_with_other_e hQ,
      conj_symm_conj_is_id σ (frame_lambda_fixed_by_galois fr σ he) Q⟩

theorem torsion_poly_coeff_fixed_by_aut (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : valuation_ring_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← conj_preserves_torsion_level_set bound_add_diophantine_approximation_bounds_7 fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem frame_coefficients_fixed_by_galois (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) {N : ℕ} {T : valuation_ring_structure W} (hS : torsion_valuation_setup W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : alg_closure ≃ₐ[K] alg_closure) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((product_linear_factors_elliptic_torsion_conjecture fr.lam (fr.homogeneous_dynamical_system N T n)).coeff i) = (product_linear_factors_elliptic_torsion_conjecture fr.lam (fr.homogeneous_dynamical_system N T n)).coeff i := by
  have height_invariance_under_field_embedding : (product_linear_factors_elliptic_torsion_conjecture fr.lam (fr.homogeneous_dynamical_system N T n)).map (σ : alg_closure →+* alg_closure) = product_linear_factors_elliptic_torsion_conjecture fr.lam (fr.homogeneous_dynamical_system N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : alg_closure ≃+* alg_closure)).toMulEquiv
      (fun Q => X - C (X_sub_C_ne_zero_2 Q)) (torsion_poly_coeff_fixed_by_aut bound_add_diophantine_approximation_bounds_7 hS fr hn)
    show (Polynomial.mapEquiv (σ : alg_closure ≃+* alg_closure)).toMulEquiv
        (∏ᶠ Q ∈ nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n), (X - C (X_sub_C_ne_zero_2 Q))) =
      ∏ᶠ Q ∈ nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n), (X - C (X_sub_C_ne_zero_2 Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (frame_lambda_fixed_by_galois fr σ he)) (torsion_level_set_finite bound_add_diophantine_approximation_bounds_7 hS fr n σ he)
    intro Q _
    simp [conj_commutes_with_coordinate]
  have := congrArg (fun p => p.coeff i) height_invariance_under_field_embedding
  simpa [Polynomial.coeff_map] using this

end Main

theorem frame_map_is_linear (bound_add_diophantine_approximation_bounds_7 : frame_is_additive_galois_conjugation_frame_maps) : frame_coefficients_in_module := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (two_torsion_field W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact frame_coefficients_fixed_by_galois bound_add_diophantine_approximation_bounds_7 hS fr hn σ (fun j => hσ _ (fr.cylinder_set_in_sigma_algebra j)) i

end

end elliptic_torsion_conjecture.F.galois_conjugation_frame_maps
