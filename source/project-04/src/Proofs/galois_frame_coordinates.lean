module
public import Proofs.weierstrass_galois_data
import Proofs.eigenvector_matrix_sign
import Proofs.galois_embedding_extension_2
import Proofs.elliptic_curve_torsion_pairing

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem zeta_is_primitive_root_mod_p : IsPrimitiveRoot (std_add_char_zmod p) p := by
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one, mul_one] at h
  rw [std_add_char_zmod, h]
  exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)

private theorem conj_condition.frame_matrix_det_is_unit {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : conj_condition σ τ₁ τ₂ S) : IsUnit S.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  have h1 := h.1
  rw [h0, ZMod.val_zero, pow_zero, ← map_one σ] at h1
  exact zeta_is_primitive_root_mod_p.ne_one (Fact.out : p.Prime).one_lt (σ.injective h1)

private theorem conjugation_preserves_anticommutation {A B S J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : B⁻¹ * S * A * J = J * (B⁻¹ * S * A) ∨ B⁻¹ * S * A * J = -(J * (B⁻¹ * S * A))) :
    S * (A * J * A⁻¹) = B * J * B⁻¹ * S ∨ S * (A * J * A⁻¹) = -(B * J * B⁻¹ * S) := by
  have h₁ : S * (A * J * A⁻¹) = B * (B⁻¹ * S * A * J) * A⁻¹ := by
    simp only [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hB]
  have h₂ : B * J * B⁻¹ * S = B * (J * (B⁻¹ * S * A)) * A⁻¹ := by
    simp only [mul_assoc, Matrix.mul_nonsing_inv _ hA, mul_one]
  rcases h with h | h
  · left
    rw [h₁, h, h₂]
  · right
    rw [h₁, h, h₂, mul_neg, neg_mul]

variable {F : Type} [Field F] {W : WeierstrassCurve F} {L : Type} [Field L] [NumberField L]

private theorem WeierstrassCurveGaloisData.galois_action_on_frame_coordinates (f : WeierstrassCurveGaloisData W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (k : Fin 3)
    (v : Fin 2 → ZMod p) : s (f.ξ a k v) = f.ξ ((s : L →+* L).comp a) k ((f.S s a).mulVec v) := by
  obtain ⟨σ, hσ, -, hw⟩ := f.conj s a
  apply f.ι.injective
  rw [← hσ, f.eq_scaled_weierstrass, f.eq_scaled_weierstrass, hw]

private theorem WeierstrassCurveGaloisData.det (f : WeierstrassCurveGaloisData W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    s f.ζ = f.ζ ^ (f.S s a).det.val := by
  obtain ⟨σ, hσ, hr, -⟩ := f.conj s a
  apply f.ι.injective
  rw [← hσ, f.root, hr, map_pow, f.root]

private theorem WeierstrassCurveGaloisData.frame_matrix_det_is_unit (f : WeierstrassCurveGaloisData W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    IsUnit (f.S s a).det := by
  obtain ⟨σ, -, h⟩ := f.conj s a
  exact h.frame_matrix_det_is_unit

theorem WeierstrassCurveGaloisData.frame_existence_for_weierstrass_curve {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : WeierstrassCurveGaloisData W p L)
    (hj : W.c₄ ^ 3 / W.Δ ≠ 0 ∧ W.c₄ ^ 3 / W.Δ ≠ 1728) (hN : supersingular_reduction_condition W p) :
    Nonempty (Frame W p L) := by
  have := f.exists_galois_extension_containing_all_shift_preimages
  obtain ⟨a₀⟩ := f.embeds
  have hinj : Function.Injective (f.ι.comp a₀) := (f.ι.comp a₀).injective
  have sieve_bound : modular_j_invariant_ratio (f.τ a₀) ≠ 0 ∧ modular_j_invariant_ratio (f.τ a₀) ≠ 1728 := by
    rw [← f.invariant a₀]
    refine ⟨fun h => hj.1 (hinj ?_), fun h => hj.2 (hinj ?_)⟩
    · rw [RingHom.comp_apply, h, map_zero]
    · rw [RingHom.comp_apply, h, map_ofNat]
  obtain ⟨e, he, cubic_diophantine_bound_for_helper_fn, hτ⟩ := f.basis a₀
  obtain ⟨J₀, hJ₀, anti_commute⟩ := torsion_pairing_anti_commutation W p hN (f.ι.comp a₀) (f.τ a₀) e he cubic_diophantine_bound_for_helper_fn hτ
  choose t ht using fun a : F →+* L => galois_automorphism_lift_2 a₀ a
  have lex_value_group : ∀ a, IsUnit (f.S (t a) a₀).det := fun a => f.frame_matrix_det_is_unit _ _
  have hact : ∀ a k v, t a (f.ξ a₀ k v) = f.ξ a k ((f.S (t a) a₀).mulVec v) := by
    intro a k v
    rw [f.galois_action_on_frame_coordinates, ht]
  have hinv : ∀ a k w, (t a).symm (f.ξ a k w) = f.ξ a₀ k ((f.S (t a) a₀)⁻¹.mulVec w) := by
    intro a k w
    rw [AlgEquiv.symm_apply_eq, hact, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (lex_value_group a),
      Matrix.one_mulVec]
  refine ⟨{
    ι := f.ι
    ζ := f.ζ
    τ := f.τ
    ξ := f.ξ
    J := fun a => f.S (t a) a₀ * J₀ * (f.S (t a) a₀)⁻¹
    S := f.S
    exists_galois_extension_containing_all_shift_preimages := f.exists_galois_extension_containing_all_shift_preimages
    embeds := f.embeds
    root := ?_
    invariant := f.invariant
    eq_scaled_weierstrass := f.eq_scaled_weierstrass
    conjunction_of_three_properties_weierstrass_torsion_effective_bo := ?_
    galois_action_on_frame_coordinates := f.galois_action_on_frame_coordinates
    det := f.det
    sj_comm_or := ?_ }⟩
  · have h1 := zeta_is_primitive_root_mod_p (p := p)
    rw [← f.root] at h1
    exact h1.of_map_of_injective f.ι.injective
  · intro a
    have hU : IsUnit (f.S (t a) a₀) := (Matrix.isUnit_iff_isUnit_det _).mpr (lex_value_group a)
    exact ⟨by rw [Matrix.trace_conj hU]; exact hJ₀.1, by rw [Matrix.det_conj hU]; exact hJ₀.2⟩
  · intro s a
    generalize hb : (s : L →+* L).comp a = b
    apply conjugation_preserves_anticommutation (lex_value_group a) (lex_value_group b)
    obtain ⟨σ, hσ, -⟩ := f.conj ((t a).trans (s.trans (t b).symm)) a₀
    have hfix : ∀ x, σ ((f.ι.comp a₀) x) = (f.ι.comp a₀) x := by
      intro x
      rw [RingHom.comp_apply, hσ]
      congr 1
      have h1 : t a (a₀ x) = a x := RingHom.congr_fun (ht a) x
      have h2 : t b (a₀ x) = b x := RingHom.congr_fun (ht b) x
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, AlgEquiv.symm_apply_eq, h2, ← hb]
      rfl
    have hM : theta_transform_condition σ (f.τ a₀) (f.τ a₀) ((f.S (t b) a₀)⁻¹ * f.S s a * f.S (t a) a₀) := by
      intro k v
      rw [← f.eq_scaled_weierstrass a₀ k v, hσ, ← f.eq_scaled_weierstrass]
      congr 1
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hact, f.galois_action_on_frame_coordinates, hb, hinv, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have level_dvd_m : ((f.S (t b) a₀)⁻¹ * f.S s a * f.S (t a) a₀).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ (lex_value_group b)).ne_zero
        (f.frame_matrix_det_is_unit s a).ne_zero) (lex_value_group a).ne_zero
    obtain ⟨S', hd', hS', hc⟩ := anti_commute σ hfix
    rcases theta_transform_condition.transported_matrix_unique_up_to_sign sieve_bound hM hS' level_dvd_m hd' with h | h
    · rw [h] at hc
      exact hc
    · rw [h, neg_mul, mul_neg, neg_inj, neg_neg] at hc
      rcases hc with hc | hc
      · exact Or.inl hc
      · right
        rw [← hc, neg_neg]

end valuation_height_bounds_4.entropy_structure
