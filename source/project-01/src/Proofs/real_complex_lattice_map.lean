module
public import Proofs.shifted_box_lattice_injectivity

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory Matrix

variable {g : ℕ}

private def real_to_complex_linear_map_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun image_of_X_in_quotient := (fun j => (image_of_X_in_quotient.1 j : ℂ)) + τ *ᵥ fun j => (image_of_X_in_quotient.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma real_to_complex_linear_map_apply (τ : Matrix (Fin g) (Fin g) ℂ)
    (image_of_X_in_quotient : (Fin g → ℝ) × (Fin g → ℝ)) :
    real_to_complex_linear_map_gaussian_theta_transformations τ image_of_X_in_quotient = (fun j => (image_of_X_in_quotient.1 j : ℂ)) + τ *ᵥ fun j => (image_of_X_in_quotient.2 j : ℂ) :=
  rfl

private lemma imaginary_part_of_matrix_vector (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma real_to_complex_map_injective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    Function.Injective (real_to_complex_linear_map_gaussian_theta_transformations τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have hasFDeriv_im_of_hasDerivAt : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [real_to_complex_linear_map_apply, imaginary_part_of_matrix_vector] using this
    simp [hasFDeriv_im_of_hasDerivAt] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [real_to_complex_linear_map_apply, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma real_to_complex_map_surjective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    Function.Surjective (real_to_complex_linear_map_gaussian_theta_transformations τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (real_to_complex_map_injective hτ)

private lemma floor_approximation_in_lattice (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    real_to_complex_linear_map_gaussian_theta_transformations τ (x, y) - scaled_integer_combination τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ shifted_box_set τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [scaled_integer_combination, real_to_complex_linear_map_apply, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma complex_approximation_by_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {M : ℕ}
    (hM : 0 < M) (z : Fin g → ℂ) :
    ∃ p q : Fin g → ℤ, z - scaled_integer_combination τ M p q ∈ shifted_box_set τ M := by
  obtain ⟨⟨x, y⟩, rfl⟩ := real_to_complex_map_surjective hτ z
  exact ⟨_, _, floor_approximation_in_lattice τ hM x y⟩

private lemma periodic_differentiable_is_constant {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {M : ℕ}
    (hM : 0 < M) {H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hper : ∀ z p q, H (z + scaled_integer_combination τ M p q) = H z) : ∃ c, ∀ z, H z = c := by
  have hK : IsCompact (real_to_complex_linear_map_gaussian_theta_transformations τ ''
      (Set.Icc 0 (fun _ => (M : ℝ)) ×ˢ Set.Icc 0 (fun _ => (M : ℝ)))) :=
    (isCompact_Icc.prod isCompact_Icc).image (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  refine hH.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩)
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, q, a, b, hab, he⟩ := complex_approximation_by_lattice hτ hM z
  have hz : H z = H (z - scaled_integer_combination τ M p q) := by
    rw [← hper (z - scaled_integer_combination τ M p q) p q, sub_add_cancel]
  rw [hz]
  refine hC _ ⟨(a, b), ⟨⟨fun j => (hab j).1.1, fun j => (hab j).1.2.le⟩,
    ⟨fun j => (hab j).2.1, fun j => (hab j).2.2.le⟩⟩, ?_⟩
  rw [he]
  rfl

private lemma quotient_periodicity_of_differentiable {P Q H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (h_log_height_nonneg_2 : ∀ᵐ z, Q z ≠ 0) (h_p_eq_hq : ∀ z, P z = H z * Q z) (v : Fin g → ℂ)
    (hper : ∀ᵐ z, P (z + v) * Q z = P z * Q (z + v)) (z : Fin g → ℂ) : H (z + v) = H z := by
  have hshift : ∀ᵐ z, Q (z + v) ≠ 0 := by
    have h0 : volume {z : Fin g → ℂ | Q z = 0} = 0 := by
      rw [ae_iff] at h_log_height_nonneg_2
      simpa using h_log_height_nonneg_2
    rw [ae_iff]
    have : {z : Fin g → ℂ | ¬Q (z + v) ≠ 0} = (fun z => z + v) ⁻¹' {z | Q z = 0} := by
      ext z
      simp
    rw [this, measure_preimage_add_right]
    exact h0
  have hae : ∀ᵐ z, H (z + v) = H z := by
    filter_upwards [h_log_height_nonneg_2, hshift, hper] with z h1 h2 h3
    rw [h_p_eq_hq, h_p_eq_hq z] at h3
    have h4 : (H (z + v) - H z) * (Q (z + v) * Q z) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · exact absurd h5 (mul_ne_zero h2 h1)
  have hcont : Continuous fun z => H (z + v) :=
    hH.continuous.comp (continuous_id.add continuous_const)
  exact congrFun ((hcont.ae_eq_iff_eq volume hH.continuous).1 hae) z

theorem analytic_chain_implies_constant : analytic_chain_to_constant := by
  intro hsq hquot g M hM L _ _ F _ _ ρ s τ' σ ε m hτ hε existence_of_differentiable_determinant_function hsep hreg
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hae, hper, hint⟩ :=
    hquot g M hM L F ρ s τ' σ ε m hτ hε existence_of_differentiable_determinant_function hsep hreg
  obtain ⟨H, hH, h_p_eq_hq⟩ := hsq g P Q hP hQ h_log_height_nonneg_2 hint
  obtain ⟨c, hc⟩ := periodic_differentiable_is_constant hτ hM hH fun z p q =>
    quotient_periodicity_of_differentiable hH h_log_height_nonneg_2 h_p_eq_hq _ (hper p q) z
  refine ⟨c, ?_⟩
  filter_upwards [hae, h_log_height_nonneg_2] with z h1 h2
  rw [h1, h_p_eq_hq z, mul_div_assoc, div_self h2, mul_one, hc]

end bounded_height_framework_2.gaussian_theta_transformations
