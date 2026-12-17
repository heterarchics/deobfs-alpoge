import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

namespace generator_power_valuation

theorem gen_pow_nonzero_and_valuation (T : hypotheses) {L : Type} [Field L] (S : galois_frame_structure L) (n : ℤ) (β : S.dependent_pair_type) :
    S.gen β ^ n ≠ 0 ∧ β.2.to_fin_conversion (S.gen β ^ n) = (n • (S.X β.1).K + n • S.indicator_divisor β.1) β.2 := by
  obtain ⟨-, -, hg, -⟩ := T.loc.skel L S
  refine ⟨zpow_ne_zero n (hg β).1, ?_⟩
  rw [β.2.valuation_int_pow_scales T.extended_scheme_structure_instance.def_X.valuation_log_index_multiplicative_height_valuation_decompositio (hg β).1 n, (hg β).2, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem zmodq_module_extension (T : hypotheses) {L : Type} [Field L] (S : galois_frame_structure L) (n : ℤ) (i : S.ι)
    (Z : Finset (valuation_subring_data_reduced_basis_valuation L (S.K i))) (c : valuation_subring_data_reduced_basis_valuation L (S.K i) → L)
    (h : 2 * (genus_2 L (S.K i) : ℤ) - 2 + Z.card < n * S.d i) :
    ∃ q ∈ (S.X i).R n (n • S.indicator_divisor i + (0 : ∀ j, divisor_data L (S.K j)) i),
      ∀ P ∈ Z, P.val (q * S.gen ⟨i, P⟩ ^ n) = c P := by
  have total_coeff_degree : (n • (S.X i).K + n • S.indicator_divisor i).degree_2 = n * S.d i := by
    rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff, galois_frame_structure.d, divisor_data.add_is_additive]
    ring
  obtain ⟨q, hq, frame_derivative_formula⟩ := T.extended_scheme_structure_instance.form.eval L (S.K i) (n • (S.X i).K + n • S.indicator_divisor i) Z
    (fun P => S.gen ⟨i, P⟩ ^ n) c (fun P _ => gen_pow_nonzero_and_valuation T S n ⟨i, P⟩) (by rw [total_coeff_degree]; exact h)
  refine ⟨q, ?_, frame_derivative_formula⟩
  simpa only [Frame.R, Pi.zero_apply, add_zero] using hq

theorem three_point_set_card {L : Type} [Field L] (S : galois_frame_structure L) (i : S.ι) :
    (S.count_in_N.preimage (Sigma.mk i) sigma_mk_injective.injOn).card = S.val i := by
  rw [Finset.card_preimage]
  unfold galois_frame_structure.val
  congr 1
  apply Finset.filter_congr
  rintro ⟨j, Q⟩ -
  constructor
  · rintro ⟨P, hP⟩
    exact (congrArg Sigma.fst hP).symm
  · rintro rfl
    exact ⟨Q, rfl⟩

end generator_power_valuation

open generator_power_valuation in
theorem is_localization_main_results : generator_power_valuation := by
  intro T L _ S E n l hB hE h_integrable_9 hn
  obtain ⟨hd, -, -, h_skel, h_log_bound_14, hmem, -⟩ := T.loc.skel L S
  have h_sym : ∀ β ∈ E, β ∈ S.count_in_N ∧ 0 < S.d β.1 := fun β hβ => by
    have := hE hβ
    simp only [galois_frame_structure.two_element_finset, Finset.mem_filter] at this
    exact this
  have commutator_in_r : ∀ i, S.d i = 0 → ∃ q ∈ (S.X i).R n (n • S.indicator_divisor i + (0 : ∀ j, divisor_data L (S.K j)) i),
      ∀ P ∈ (E.image S.H_dominates_image).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * l (S.H_dominates_image ⟨i, P⟩) := by
    intro i hi
    apply zmodq_module_extension T S n i
    have hg := (hB.1 i).2 hi
    have hcard : ((E.image S.H_dominates_image).preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP P' hP'
      rw [Finset.mem_preimage, Finset.mem_image] at hP hP'
      obtain ⟨β, h_beta_prop, hβ⟩ := hP
      obtain ⟨β', h_beta_2, hβ'⟩ := hP'
      have beta_prime_bound := (h_sym β h_beta_prop).1
      have h_first_component_8 := (h_sym β' h_beta_2).1
      obtain ⟨global_presentation_existence_conjecture_trivial, -⟩ := (h_log_bound_14 hB β beta_prime_bound).2 (hE h_beta_prop)
      obtain ⟨-, -, -, hiff⟩ := h_skel β beta_prime_bound global_presentation_existence_conjecture_trivial
      have hc := (hiff (S.H_dominates_image β') (S.action_membership_equiv.mpr h_first_component_8)).mp (by rw [hβ', hβ])
      rcases hc with h | h
      · rw [hβ', hβ] at h
        exact (sigma_mk_injective h).symm
      · exfalso
        exact h_integrable_9 β h_beta_prop (S.conjugation_injective h ▸ h_beta_2)
    rw [hi, mul_zero, hg]
    push_cast
    omega
  choose yb hyb h_valuation_eq_one_4 using commutator_in_r
  let y₁ : ∀ i, S.K i := fun i => if h : S.d i = 0 then yb i h else 0
  have hy₁ : ∀ i (h : S.d i = 0), y₁ i = yb i h := fun i h => by simp [y₁, h]
  have hst : ∀ i, 0 < S.d i → ∃ q ∈ (S.X i).R n (n • S.indicator_divisor i + (0 : ∀ j, divisor_data L (S.K j)) i),
      ∀ P ∈ S.count_in_N.preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) =
          (-1) ^ n * (S.H_dominates_image ⟨i, P⟩).2.val (y₁ (S.H_dominates_image ⟨i, P⟩).1 * S.gen (S.H_dominates_image ⟨i, P⟩) ^ n) := by
    intro i hi
    apply zmodq_module_extension T S n i
    rw [three_point_set_card]
    have := hd i
    nlinarith
  choose Y_sum_component unique_derivation_implies_homogeneous_irreducibility h_homogeneous_2 using hst
  let y : ∀ i, S.K i := fun i => if h : S.d i = 0 then y₁ i else Y_sum_component i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))
  have hy0 : ∀ i, S.d i = 0 → y i = y₁ i := fun i h => by simp [y, h]
  have hy1 : ∀ i (h : 0 < S.d i), y i = Y_sum_component i h := fun i h => by simp [y, h.ne']
  have h_dominates_zero : ∀ β ∈ S.count_in_N, 0 < S.d β.1 → S.d (S.H_dominates_image β).1 = 0 := fun β hβ h => by
    have := (hB.2 (S.H_dominates_image β) (S.action_membership_equiv.mpr hβ)).mpr (by rw [S.involution_is_identity]; exact h)
    exact this
  have approx_alt_form : ∀ a : L, (-1 : L) ^ n * ((-1) ^ n * a) = a := fun a => by
    rw [← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  refine ⟨y, (hmem n 0 y (fun _ _ => by simp)).mpr ⟨fun i => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  · by_cases h : S.d i = 0
    · rw [hy0 i h, hy₁ i h]
      exact hyb i h
    · rw [hy1 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))]
      exact unique_derivation_implies_homogeneous_irreducibility i _
  · obtain ⟨i, P⟩ := β
    rcases (hB.1 i).1.eq_or_lt with h | h
    ·
      have hj := (hB.2 ⟨i, P⟩ hβ).mp h.symm
      have hon := S.action_membership_equiv.mpr hβ
      generalize hγ : S.H_dominates_image ⟨i, P⟩ = γ at hj hon ⊢
      obtain ⟨j, Q⟩ := γ
      have hγ' : S.H_dominates_image ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.involution_is_identity]
      have frame_derivative_formula := h_homogeneous_2 j hj Q (Finset.mem_preimage.mpr hon)
      rw [hγ'] at frame_derivative_formula
      show P.val (y i * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * Q.val (y j * S.gen ⟨j, Q⟩ ^ n)
      rw [hy0 i h.symm, hy1 j hj, frame_derivative_formula, approx_alt_form]
    ·
      have frame_derivative_formula := h_homogeneous_2 i h P (Finset.mem_preimage.mpr hβ)
      rw [hy1 i h, hy0 _ (h_dominates_zero _ hβ h)]
      exact frame_derivative_formula
  · obtain ⟨beta_prime_bound, h_le_min⟩ := h_sym β hβ
    obtain ⟨i, P⟩ := β
    have hj := h_dominates_zero _ beta_prime_bound h_le_min
    have frame_derivative_formula := h_homogeneous_2 i h_le_min P (Finset.mem_preimage.mpr beta_prime_bound)
    show P.val (y i * S.gen ⟨i, P⟩ ^ n) = l ⟨i, P⟩
    rw [hy1 i h_le_min, frame_derivative_formula]
    generalize hγ : S.H_dominates_image ⟨i, P⟩ = γ at hj ⊢
    obtain ⟨j, Q⟩ := γ
    have hγ' : S.H_dominates_image ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.involution_is_identity]
    have hb := h_valuation_eq_one_4 j hj Q (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨⟨i, P⟩, hβ, hγ⟩))
    rw [hγ'] at hb
    show (-1) ^ n * Q.val (y₁ j * S.gen ⟨j, Q⟩ ^ n) = l ⟨i, P⟩
    rw [hy₁ j hj, hb, approx_alt_form]

end bounded_height_framework.scheme_height_bounds.Loc
