import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.conjugated_derivations_and_germs

open bounded_height_framework.reduced_basis_valuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

def conjugate_derivation_by_ring_equiv (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) : Derivation Ω F F where
  toFun f := τ (D (τ.symm f))
  map_add' a b := by simp
  map_smul' c f := by
    have hs : τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      apply τ.injective; simp [hτ]
    simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply, Derivation.leibniz,
      Derivation.map_algebraMap]
    simp [hτ]
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem conjugated_derivation_apply (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (f : F) :
    conjugate_derivation_by_ring_equiv D σ τ hτ f = τ (D (τ.symm f)) := rfl

theorem conjugated_derivation_nonvanishing (L : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) :
    X.D (τ X.x) ≠ 0 ∧ ∀ q ∈ X.R 3 0, τ q * X.D (τ X.x) ^ 3 ∈ X.R 3 0 := by
  set d := X.D (τ X.x) with hd
  have hD' : conjugate_derivation_by_ring_equiv X.D σ τ hτ (τ X.x) = 1 := by simp [conjugated_derivation_apply, X.hD]
  have house_one_le_one_house_function_and_theta_polynomials := L.derivation_scaling_value Ω F (conjugate_derivation_by_ring_equiv X.D σ τ hτ) X.D (τ X.x) hD'
  have hDf : ∀ f, X.D f = d * τ (X.D (τ.symm f)) := fun f => by
    conv_lhs => rw [house_one_le_one_house_function_and_theta_polynomials]
    rfl
  have moller_character_formula : d ≠ 0 := by
    intro h0
    have := hDf X.x
    rw [X.hD, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨moller_character_formula, fun q hq => ?_⟩
  have hsymm : ∀ c, τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    apply τ.injective; simp [hτ]
  let φ : FieldIsomorphism Ω F F := ⟨τ.symm, σ.symm, hsymm⟩
  have hE : ∀ (P : valuation_subring_data_reduced_basis_valuation Ω F), ((3 : ℤ) • X.K + 0 : divisor_data Ω F) P = 3 * X.K P := fun P => by
    simp
  have hq' := (L.valuation_ring_membership Ω F _ q).mp hq
  refine (L.valuation_ring_membership Ω F _ _).mpr fun P' => ?_
  rw [hE]
  by_cases zero_character_bounded_denominator : q = 0
  · rw [zero_character_bounded_denominator, map_zero, zero_mul]; exact Or.inl rfl
  set P := P'.map_3 φ
  have add_order_eq_n : ∀ g : F, P'.to_fin_conversion (τ g) = P.to_fin_conversion g := fun g => by
    have := (L.frame_place_compat Ω F F φ P' (τ g)).1
    simpa [φ] using this.symm
  obtain ⟨z, hz⟩ := L.h_val_surjective Ω F P
  have hz' : P'.to_fin_conversion (τ z) = 1 := by rw [add_order_eq_n, hz]
  obtain ⟨hDz, hKP⟩ := X.frame_derivative_and_K_identity L.trivial_on_base L.exists_derivation_unit L.derivation_scaling_value L.frame_k_formula P hz
  obtain ⟨-, h_frame_deriv⟩ := X.frame_derivative_and_K_identity L.trivial_on_base L.exists_derivation_unit L.derivation_scaling_value L.frame_k_formula P' hz'
  have h_frame_deriv_3 : X.D (τ z) = d * τ (X.D z) := by rw [hDf]; simp
  have tau_nonzero : τ (X.D z) ≠ 0 := by simpa using hDz
  have h_remaining_22 : τ q ≠ 0 := by simpa using zero_character_bounded_denominator
  have h1 : P'.to_fin_conversion (X.D (τ z)) = P'.to_fin_conversion d + P.to_fin_conversion (X.D z) := by
    rw [h_frame_deriv_3, L.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P' _ _ moller_character_formula tau_nonzero, add_order_eq_n]
  have h2 : P'.to_fin_conversion (τ q * d ^ 3) = P.to_fin_conversion q + 3 * P'.to_fin_conversion d := by
    rw [L.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P' _ _ h_remaining_22 (pow_ne_zero 3 moller_character_formula), add_order_eq_n, P'.valuation_nat_pow_scales L.valuation_log_index_multiplicative_height_valuation_decompositio moller_character_formula]
    push_cast; ring
  have h3 := ((hq' P).resolve_left zero_character_bounded_denominator)
  rw [hE, hKP] at h3
  right
  rw [h_frame_deriv, h1, h2]
  linarith

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.conjugated_derivations_and_germs
