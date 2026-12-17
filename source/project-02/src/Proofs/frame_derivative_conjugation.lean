import Proofs.flat_derivation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

namespace frame_derivative_conjugation

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem additive_map_zero (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion (0 : F) = 0 := by
  have h_set_eq_singleton : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    exact ⟨fun _ => trivial, fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩⟩
  have hn : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
    rw [h_set_eq_singleton]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [valuation_subring_data_reduced_basis_valuation.to_fin_conversion, P.R.zero_mem, hn]

theorem root_not_in_base_image [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F}
    (hz : P.to_fin_conversion z = 1) (c : k) : z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, additive_map_zero] at hz
    exact absurd hz (by norm_num)
  · rw [hL.trivial_on_base k F P c hc] at hz
    exact absurd hz (by norm_num)

theorem frame_derivative_nonzero_at_root_frame_derivative_conjugation [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F)
    {z : F} (hz : P.to_fin_conversion z = 1) : X.D z ≠ 0 := by
  intro h0
  obtain ⟨D', hD'⟩ := hL.exists_derivation_unit k F z (root_not_in_base_image hL P hz)
  have hD := hL.derivation_scaling_value k F D' X.D z hD'
  rw [h0, zero_smul] at hD
  have := X.hD
  rw [hD] at this
  simp at this

def conjugate_derivation_by_ring_equiv (j : F ≃ₐ[k] F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk' (j.toLinearMap ∘ₗ D.toLinearMap ∘ₗ j.symm.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl

theorem conjugated_derivation_apply (j : F ≃ₐ[k] F) (D : Derivation k F F) (f : F) :
    conjugate_derivation_by_ring_equiv j D f = j (D (j.symm f)) := rfl

theorem frame_derivative_of_automorphism_image [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (j : F ≃ₐ[k] F) (f : F) :
    X.D (j f) = X.D (j X.x) * j (X.D f) := by
  have h1 : conjugate_derivation_by_ring_equiv j X.D (j X.x) = 1 := by
    rw [conjugated_derivation_apply, AlgEquiv.symm_apply_apply, X.hD, map_one]
  have hD := hL.derivation_scaling_value k F (conjugate_derivation_by_ring_equiv j X.D) X.D (j X.x) h1
  conv_lhs => rw [hD]
  rw [Derivation.smul_apply, conjugated_derivation_apply, AlgEquiv.symm_apply_apply, smul_eq_mul]

theorem frame_derivative_of_j_x_nonzero [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (j : F ≃ₐ[k] F) :
    X.D (j X.x) ≠ 0 := by
  intro h0
  have h := frame_derivative_of_automorphism_image hL X j (j.symm X.x)
  rw [AlgEquiv.apply_symm_apply, X.hD, h0, zero_mul] at h
  exact one_ne_zero h

theorem frame_ring_membership_under_conjugation [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (j : F ≃ₐ[k] F) {q : F}
    (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 ∈ X.R 2 0 := by
  unfold Frame.R at hq ⊢
  rw [hL.valuation_ring_membership] at hq ⊢
  intro Q
  let ψ : FieldIsomorphism k F F := ⟨j.symm.toRingEquiv, RingEquiv.refl k, fun c => by simp⟩
  set P := Q.map_3 ψ
  have add_order_eq_n : ∀ g, Q.to_fin_conversion g = P.to_fin_conversion (j.symm g) := fun g =>
    ((hL.frame_place_compat k F F ψ Q g).1).symm
  obtain ⟨z, hz⟩ := hL.h_val_surjective k F P
  have hz' : Q.to_fin_conversion (j z) = 1 := by rw [add_order_eq_n, AlgEquiv.symm_apply_apply, hz]
  have h_spectral_bound := hL.frame_k_formula k F X Q (j z) hz'
  have hKP := hL.frame_k_formula k F X P z hz
  set c := X.D (j X.x)
  have hc0 : c ≠ 0 := frame_derivative_of_j_x_nonzero hL X j
  set u := j.symm c with hu
  have hu0 : u ≠ 0 := by simpa [hu] using hc0
  have hDz := frame_derivative_nonzero_at_root_frame_derivative_conjugation hL X P hz
  have neg_j_tau_product := hq P
  by_cases zero_character_bounded_denominator : q = 0
  · left
    simp [zero_character_bounded_denominator]
  right
  have e1 : Q.to_fin_conversion (X.D (j z)) = P.to_fin_conversion u + P.to_fin_conversion (X.D z) := by
    rw [frame_derivative_of_automorphism_image hL X j z, add_order_eq_n, map_mul, AlgEquiv.symm_apply_apply,
      hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hu0 hDz]
  have e2 : Q.to_fin_conversion (j q * c ^ 2) = P.to_fin_conversion q + 2 * P.to_fin_conversion u := by
    rw [add_order_eq_n, map_mul, map_pow, AlgEquiv.symm_apply_apply, pow_two,
      hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ zero_character_bounded_denominator (mul_ne_zero hu0 hu0), hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hu0 hu0]
    ring
  rcases neg_j_tau_product with h | h
  · exact absurd h zero_character_bounded_denominator
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at h ⊢
  rw [e2]
  rw [hKP] at h
  rw [h_spectral_bound, e1]
  linarith

theorem frame_conjugation_identity [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (X : Frame k F) (hV : frame_separates_derivations X)
    (j : F ≃ₐ[k] F) {q : F} (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 = q := by
  obtain ⟨-, θ, homomorphism_lift_via_surjection, -, -, hlast⟩ := hP k F X
  have hq' := frame_ring_membership_under_conjugation hL X j hq
  have hθ : ∀ d : Derivation ℤ k k,
      θ d ⟨j q * X.D (j X.x) ^ 2, hq'⟩ = θ d ⟨q, hq⟩ := fun d =>
    hlast j.toRingEquiv (RingEquiv.refl k) (fun c => by simp) d d (fun c => rfl) ⟨q, hq⟩
      ⟨j q * X.D (j X.x) ^ 2, hq'⟩ rfl
  have hsub := Submodule.sub_mem _ hq' hq
  have h0 := hV _ hsub fun d a ha => by
    rw [homomorphism_lift_via_surjection d a ha ⟨_, hsub⟩]
    have : (⟨j q * X.D (j X.x) ^ 2 - q, hsub⟩ : X.R 2 0) =
        ⟨j q * X.D (j X.x) ^ 2, hq'⟩ - ⟨q, hq⟩ := rfl
    rw [this, map_sub, hθ, sub_self]
  exact sub_eq_zero.mp h0

end frame_derivative_conjugation

open frame_derivative_conjugation in
theorem lattice_reduction_implies_trivial_automorphism : prop_implication_e_derivation_extension_lattice_reduction := by
  intro hL hP k F _ _ _ _ X hg hV j
  have norm_inv_two_complex_le_one : X.D (j X.x) ^ 2 ≠ 0 := pow_ne_zero 2 (frame_derivative_of_j_x_nonzero hL X j)
  have hgen := hL.frame_ratio_gen_field k F X 2 (Or.inl ⟨rfl, hg⟩)
  have key : ∀ f ∈ IntermediateField.adjoin k
      {f : F | ∃ q ∈ X.R 2 0, ∃ q' ∈ X.R 2 0, q' ≠ 0 ∧ f = q / q'}, j f = f := fun f hf => by
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, hq, q', hq', -, rfl⟩ := hx
      rw [map_div₀, eq_div_of_mul_eq norm_inv_two_complex_le_one (frame_conjugation_identity hL hP X hV j hq),
        eq_div_of_mul_eq norm_inv_two_complex_le_one (frame_conjugation_identity hL hP X hV j hq'), div_div_div_cancel_right₀ norm_inv_two_complex_le_one]
    | algebraMap x => exact j.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  ext f
  rw [AlgEquiv.one_apply]
  exact key f (hgen ▸ IntermediateField.mem_top)

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
