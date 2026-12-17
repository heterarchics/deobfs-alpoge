module
public import Proofs.theta_modular_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private theorem galois_invariant_ideal_element_exists {L σ : Type*} [Field L] (i : L →+* ℂ)
    (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ Q ∈ I, Q ≠ 0 → Q.support.card = n → ∃ R ∈ I, R ≠ 0 ∧ R.support ⊆ Q.support ∧
      ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro Q hQ h_log_height_nonneg_2 hn
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp h_log_height_nonneg_2)
  have hc : Q.coeff m ≠ 0 := mem_support_iff.mp hm
  set Q' := C (Q.coeff m)⁻¹ * Q with hQ'
  have h_q_prime_mem : Q' ∈ I := I.mul_mem_left _ hQ
  have hcoeff : ∀ k, Q'.coeff k = (Q.coeff m)⁻¹ * Q.coeff k := fun k => coeff_C_mul _ _ _
  have hsupp : Q'.support = Q.support := by
    ext k
    simp [mem_support_iff, hcoeff, hc]
  have hm1 : Q'.coeff m = 1 := by rw [hcoeff]; exact inv_mul_cancel₀ hc
  by_cases h : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → Q'.map (φ : ℂ →+* ℂ) = Q'
  · refine ⟨Q', h_q_prime_mem, fun h0 => ?_, by rw [hsupp], h⟩
    rw [h0] at hm1
    simp at hm1
  · simp only [not_forall, exists_prop] at h
    obtain ⟨φ, hφ, kernel_nonzero⟩ := h
    set D := Q' - Q'.map (φ : ℂ →+* ℂ) with hD
    have h_mem_ideal_3 : D ∈ I := I.sub_mem h_q_prime_mem (hI φ hφ Q' h_q_prime_mem)
    have hD0 : D ≠ 0 := sub_ne_zero.mpr (Ne.symm kernel_nonzero)
    have h_clearable_product : ∀ k, D.coeff k = Q'.coeff k - φ (Q'.coeff k) := fun k => by
      simp [hD, coeff_map]
    have support_subset_erase : D.support ⊆ Q.support.erase m := by
      intro k hk
      rw [mem_support_iff] at hk
      rw [Finset.mem_erase]
      constructor
      · rintro rfl
        apply hk
        rw [h_clearable_product, hm1, map_one, sub_self]
      · rw [← hsupp, mem_support_iff]
        intro h0
        apply hk
        rw [h_clearable_product, h0, map_zero, sub_zero]
    have hlt : D.support.card < n :=
      hn ▸ lt_of_le_of_lt (Finset.card_le_card support_subset_erase) (Finset.card_erase_lt_of_mem hm)
    obtain ⟨R, hRI, r_nonneg, hRs, hih_result⟩ := ih _ hlt D h_mem_ideal_3 hD0 rfl
    exact ⟨R, hRI, r_nonneg, hRs.trans (support_subset_erase.trans (Finset.erase_subset _ _)), hih_result⟩

private theorem galois_invariant_in_map_comap (hfix : field_range_fix_property) {L σ : Type} [Field L]
    [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ)) {R : MvPolynomial σ ℂ}
    (hRI : R ∈ I) (hR : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R) :
    R ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  have hrange : R ∈ Set.range (MvPolynomial.map i) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨k, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    refine hfix L i _ fun φ hφ => ?_
    simpa [coeff_map] using congrArg (fun p : MvPolynomial σ ℂ => p.coeff k) (hR φ hφ)
  obtain ⟨q, rfl⟩ := hrange
  exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr hRI)

private theorem bounded_support_element_in_map_comap (hfix : field_range_fix_property) {L σ : Type}
    [Field L] [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ P ∈ I, P.support.card = n →
      P ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro P hP hn
  by_cases hP0 : P = 0
  · rw [hP0]
    exact Ideal.zero_mem _
  obtain ⟨R, hRI, r_nonneg, hRs, hih_result⟩ := galois_invariant_ideal_element_exists i I hI _ P hP hP0 rfl
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp r_nonneg)
  have quadratic_fourier_bound : R.coeff m ≠ 0 := mem_support_iff.mp hm
  have leading_coeff_in_ideal := galois_invariant_in_map_comap hfix i I hRI hih_result
  set P' := P - C (P.coeff m * (R.coeff m)⁻¹) * R with hP'
  have h_p_in_i : P' ∈ I := I.sub_mem hP (I.mul_mem_left _ hRI)
  have hcoe : ∀ k, P'.coeff k = P.coeff k - P.coeff m * (R.coeff m)⁻¹ * R.coeff k := fun k => by
    rw [hP', coeff_sub, coeff_C_mul]
  have h_support_subset_3 : P'.support ⊆ P.support.erase m := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_erase]
    constructor
    · rintro rfl
      apply hk
      rw [hcoe, mul_assoc, inv_mul_cancel₀ quadratic_fourier_bound, mul_one, sub_self]
    · rw [mem_support_iff]
      intro h0
      apply hk
      have h_intro_var_76 : R.coeff k = 0 := by
        by_contra h'
        exact mem_support_iff.mp (hRs (mem_support_iff.mpr h')) h0
      rw [hcoe, h0, h_intro_var_76, mul_zero, sub_zero]
  have hlt : P'.support.card < n :=
    hn ▸ lt_of_le_of_lt (Finset.card_le_card h_support_subset_3) (Finset.card_erase_lt_of_mem (hRs hm))
  have h_ih_result_4 := ih _ hlt P' h_p_in_i rfl
  have hsum : P = P' + C (P.coeff m * (R.coeff m)⁻¹) * R := by
    rw [hP', sub_add_cancel]
  rw [hsum]
  exact Ideal.add_mem _ h_ih_result_4 (Ideal.mul_mem_left _ _ leading_coeff_in_ideal)

theorem field_range_implies_ideal_map_comap : implies_field_range_to_ideal := by
  intro hfix L _ _ i ι _ I hI P hP
  exact bounded_support_element_in_map_comap hfix i I hI _ P hP rfl

end bounded_height_framework_2.gaussian_theta_transformations
