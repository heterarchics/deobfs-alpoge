import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace galois_automorphism_special_places

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

theorem degree_bounded_by_max (D : divisor_data L K) (h : ∀ Q, 0 ≤ D Q) (P : valuation_subring_data_reduced_basis_valuation L K) : D P ≤ D.degree_2 := by
  classical
  unfold divisor_data.degree_2 Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem galois_aut_identity_from_fixed_generator (σ : K ≃ₐ[L] K) (x : K) (hx : IntermediateField.adjoin L {x} = ⊤) (h : σ x = x) : σ = 1 := by
  have key : (σ : K →ₐ[L] K).comp (IntermediateField.adjoin L ({x} : Set K)).val =
      (IntermediateField.adjoin L ({x} : Set K)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    have hy' : y = x := Set.mem_singleton_iff.1 hy
    subst hy'
    simpa using h
  ext a
  have ha : a ∈ IntermediateField.adjoin L {x} := by rw [hx]; trivial
  have := DFunLike.congr_fun key ⟨a, ha⟩
  rw [AlgEquiv.one_apply]
  simpa using this

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem gen_frame_properties (hC : conjecture_bundle_reduced_basis_valuation) (h_intro_assumption_3 : group_action_on_matroid) (X : Frame L K) (P Q : valuation_subring_data_reduced_basis_valuation L K) (x : K)
    (hxP : P.to_fin_conversion x = 1) (hxQ : Q.to_fin_conversion x = -1) (hxR : ∀ R : valuation_subring_data_reduced_basis_valuation L K, R ≠ P → R ≠ Q → R.to_fin_conversion x = 0)
    (hgen : IntermediateField.adjoin L {x} = ⊤) (φ : K ≃ₐ[L] K) :
    (base_tag_true φ P = P → base_tag_true φ Q = Q → galois_ratio_value φ P * galois_ratio_value φ Q = 1) ∧ (base_tag_true φ P = Q → base_tag_true φ Q = P → φ ^ 2 = 1) := by
  obtain ⟨-, -, hA⟩ := h_intro_assumption_3 L K X
  have hbij := (hA φ φ).2.2.2.1
  have pred_trace := (hA φ φ).2.2.2.2.1
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_alt_zero_maps_to_zero] at hxP
    exact absurd hxP (by norm_num)
  have h_phi_x_ne_zero : φ x ≠ 0 := inj φ x hx0
  constructor
  · intro hP hQ
    have add_order_eq_n : ∀ R : valuation_subring_data_reduced_basis_valuation L K, R.to_fin_conversion (φ x / x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [(base_tag_true φ R').valuation_div_subtracts hM h_phi_x_ne_zero hx0, (pred_trace R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, sub_self]
      by_cases h2 : R' = Q
      · rw [h2, hQ, sub_self]
      have hne1 : base_tag_true φ R' ≠ P := fun h => h1 (hbij.1 (h.trans hP.symm))
      have hne2 : base_tag_true φ R' ≠ Q := fun h => h2 (hbij.1 (h.trans hQ.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2, sub_self]
    obtain ⟨c, hc⟩ := hC.valuation_ring_implies_base_2 L K _ (fun R => Or.inr (add_order_eq_n R).ge)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact div_ne_zero h_phi_x_ne_zero hx0 hc
    have neg_j_matrix_linear_form := (((hA φ φ).2.2.2.2.2.2 P hP).1 x hx0).2
    have h_zmod2 := (((hA φ φ).2.2.2.2.2.2 Q hQ).1 x hx0).2
    rw [hc, P.val_algebraMap_eq_id hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, hxP, zpow_one] at neg_j_matrix_linear_form
    rw [hc, Q.val_algebraMap_eq_id hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, hxQ, zpow_neg_one] at h_zmod2
    have h_con_seq : galois_ratio_value φ Q ≠ 0 := by
      intro h
      rw [h, inv_zero] at h_zmod2
      exact hc0 h_zmod2
    rw [← neg_j_matrix_linear_form, h_zmod2, inv_mul_cancel₀ h_con_seq]
  · intro hP hQ
    have add_order_eq_n : ∀ R : valuation_subring_data_reduced_basis_valuation L K, R.to_fin_conversion (φ x * x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [hM L K _ _ _ h_phi_x_ne_zero hx0, (pred_trace R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, hxP, hxQ]; norm_num
      by_cases h2 : R' = Q
      · rw [h2, hQ, hxP, hxQ]; norm_num
      have hne1 : base_tag_true φ R' ≠ P := fun h => h2 (hbij.1 (h.trans hQ.symm))
      have hne2 : base_tag_true φ R' ≠ Q := fun h => h1 (hbij.1 (h.trans hP.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2]
      norm_num
    obtain ⟨c, hc⟩ := hC.valuation_ring_implies_base_2 L K _ (fun R => Or.inr (add_order_eq_n R).ge)
    have hc0 : algebraMap L K c ≠ 0 := by rw [← hc]; exact mul_ne_zero h_phi_x_ne_zero hx0
    have hφ : φ x = algebraMap L K c / x := eq_div_of_mul_eq hx0 hc
    have h2 : (φ ^ 2) x = x := by
      rw [pow_two, AlgEquiv.mul_apply, hφ, map_div₀, AlgEquiv.commutes, hφ]
      field_simp
    exact galois_aut_identity_from_fixed_generator (φ ^ 2) x hgen h2

theorem frame_K_of_other_place (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame L K) (P Q : valuation_subring_data_reduced_basis_valuation L K) (x : K)
    (hxP : P.to_fin_conversion x = 1) (hxQ : Q.to_fin_conversion x = -1) (hxR : ∀ R : valuation_subring_data_reduced_basis_valuation L K, R ≠ P → R ≠ Q → R.to_fin_conversion x = 0)
    (R : valuation_subring_data_reduced_basis_valuation L K) (r_ne_p : R ≠ P) (rational_submodule_ext : R ≠ Q) : X.K R = -R.to_fin_conversion (X.D x) := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_alt_zero_maps_to_zero] at hxP
    exact absurd hxP (by norm_num)
  have h_upper_tail_6 : ∀ R' : valuation_subring_data_reduced_basis_valuation L K, R' ≠ Q → R'.upper_tail_sup 0 x := by
    intro R' hR'
    right
    by_cases h : R' = P
    · rw [h, hxP]; norm_num
    · rw [hxR R' h hR']
  obtain ⟨t, ht⟩ : ∃ t, t = x - algebraMap L K (R.val x) := ⟨_, rfl⟩
  have height_eq_one_when_in_ring : R.upper_tail_sup 1 t := by rw [ht]; exact R.val_residue_exists hC.val_residue_approx (h_upper_tail_6 R rational_submodule_ext)
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h
    rw [ht, sub_eq_zero] at h
    by_cases hc : R.val x = 0
    · rw [hc, map_zero] at h; exact hx0 h
    · rw [h, hC.trivial_on_base L K P _ hc] at hxP; exact absurd hxP (by norm_num)
  have h_upper_tail_3 : ∀ R' : valuation_subring_data_reduced_basis_valuation L K, R' ≠ Q → R'.upper_tail_sup 0 t := fun R' h => by
    rw [ht]; exact R'.val_sub_valuation_algebraic_properties_3 hM hC.multiplicative_to_additive_valuation (h_upper_tail_6 R' h) (R'.zero_algebraMap hC.trivial_on_base _)
  have h_subalgebra_incl : Q.upper_tail_sup (-1) t := by
    rw [ht]
    exact Q.val_sub_valuation_algebraic_properties_3 hM hC.multiplicative_to_additive_valuation (Or.inr (le_of_eq hxQ.symm)) (Q.val_mono_valuation_algebraic_properties_3 (by norm_num) (Q.zero_algebraMap hC.trivial_on_base _))
  have hD0 : ∀ R', 0 ≤ (property_closed_under_division L t + Finsupp.single Q 1 : divisor_data L K) R' := by
    intro R'
    rw [Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 height_of_finite_family_nonneg, Finsupp.single_apply]
    by_cases h : R' = Q
    · rw [if_pos h.symm, h]
      have := (Q.iff_le_valuation height_of_finite_family_nonneg).1 h_subalgebra_incl
      omega
    · rw [if_neg (Ne.symm h)]
      have := (R'.iff_le_valuation height_of_finite_family_nonneg).1 (h_upper_tail_3 R' h)
      omega
  have hs1 : divisor_data.degree_2 (Finsupp.single Q (1 : ℤ) : divisor_data L K) = 1 := by simp [divisor_data.degree_2]
  have hle := degree_bounded_by_max _ hD0 R
  rw [divisor_data.add_is_additive, hC.valuation_sep L K t height_of_finite_family_nonneg, zero_add, hs1, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 height_of_finite_family_nonneg,
    Finsupp.single_apply, if_neg (Ne.symm rational_submodule_ext)] at hle
  have hto : R.to_fin_conversion t = 1 := by
    have := (R.iff_le_valuation height_of_finite_family_nonneg).1 height_eq_one_when_in_ring
    omega
  have h_diff_det : X.D t = X.D x := by rw [ht, map_sub, X.D.map_algebraMap, sub_zero]
  rw [hC.frame_k_formula L K X R t hto, h_diff_det]

theorem existence_of_frame_element (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame L K) (P Q : valuation_subring_data_reduced_basis_valuation L K) (hg : genus_2 L K = 0) (hPQ : P ≠ Q) (x : K)
    (hxP : P.to_fin_conversion x = 1) (hxQ : Q.to_fin_conversion x = -1) (hxR : ∀ R : valuation_subring_data_reduced_basis_valuation L K, R ≠ P → R ≠ Q → R.to_fin_conversion x = 0) :
    ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) = 1 ∧
      Q.val (y * (Q.frame_K_of_other_place / X.D Q.frame_K_of_other_place) ^ 2) = 1 := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hI := hC.valuation_ring_membership
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_alt_zero_maps_to_zero] at hxP
    exact absurd hxP (by norm_num)
  obtain ⟨rep_zero_witness, hKP⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hxP
  have hxi : Q.to_fin_conversion x⁻¹ = 1 := by rw [Q.valuation_inv_negates hM hx0, hxQ]; norm_num
  obtain ⟨frame_deriv_pair, h_derivative⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula Q hxi
  have hlb : X.D x⁻¹ * x = -(x⁻¹ * X.D x) := by
    have h := X.D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx0, X.D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h.symm
  have h_spectral_bound : X.K Q = -(Q.to_fin_conversion (X.D x)) - 2 := by
    have := congrArg Q.to_fin_conversion hlb
    rw [hM L K Q _ _ frame_deriv_pair hx0, Q.valuation_neg_symmetry hM, hM L K Q _ _ (inv_ne_zero hx0) rep_zero_witness, Q.valuation_inv_negates hM hx0, hxQ] at this
    rw [h_derivative]
    linarith
  have hy0 : (X.D x / x) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero rep_zero_witness hx0)
  have hyo : ∀ R : valuation_subring_data_reduced_basis_valuation L K, R.to_fin_conversion ((X.D x / x) ^ 2) = 2 * (R.to_fin_conversion (X.D x) - R.to_fin_conversion x) := by
    intro R
    rw [R.valuation_nat_pow_scales hM (div_ne_zero rep_zero_witness hx0), R.valuation_div_subtracts hM rep_zero_witness hx0]
    push_cast
    ring
  have y_in_invertible_opens : (X.D x / x) ^ 2 ∈ X.R 2 (.single P 2 + .single Q 2) := by
    show _ ∈ bounded_element_submodule L _
    rw [hI]
    intro R
    rw [R.iff_le_valuation hy0, hyo]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : R = P
    · rw [h1, if_pos rfl, if_neg (Ne.symm hPQ), hxP, hKP]
      omega
    by_cases h2 : R = Q
    · rw [h2, if_pos rfl, if_neg hPQ, hxQ, h_spectral_bound]
      omega
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), hxR R h1 h2, frame_K_of_other_place hC X P Q x hxP hxQ hxR R h1 h2]
    omega
  have hs : ∀ R : valuation_subring_data_reduced_basis_valuation L K, divisor_data.degree_2 (Finsupp.single R (2 : ℤ) : divisor_data L K) = 2 :=
    fun R => by simp [divisor_data.degree_2]
  have total_coeff_degree : ((2 : ℤ) • X.K + (Finsupp.single P 2 + Finsupp.single Q 2)).degree_2 = 0 := by
    rw [divisor_data.add_is_additive, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hC.rank_formula_3 L K X, hs, hs, hg]
    norm_num
  have hdim := hC.rank_upper_bound_2 L K _ (le_of_eq total_coeff_degree.symm)
  rw [total_coeff_degree] at hdim
  have dim_formula : (finrank L ↥(X.R 2 (.single P 2 + .single Q 2)) : ℤ) ≤ 0 + 1 := hdim
  have hfin : FiniteDimensional L (X.R 2 (.single P 2 + .single Q 2)) := hC.h_finite_dim_7 L K _
  have heq : L ∙ (X.D x / x) ^ 2 = X.R 2 (.single P 2 + .single Q 2) := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 y_in_invertible_opens)
    rw [finrank_span_singleton hy0]
    omega
  refine ⟨_, heq.symm, ?_, ?_⟩
  · have hz := P.valuation_uniformizer_val hC.h_val_surjective
    have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
    obtain ⟨hDz, h_valuation_power⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
    have h_ring_map_eval := hC.residue_log_deriv L K X P x hx0
    rw [hxP, Int.cast_one] at h_ring_map_eval
    have independent_on_Z : P.upper_tail_sup (-(X.K P) - 1) (X.D x / x) := by
      rw [P.iff_le_valuation (div_ne_zero rep_zero_witness hx0), P.valuation_div_subtracts hM rep_zero_witness hx0, hxP, hKP]
      omega
    have h_forall_ideal_sheaf := hC.frame_eval_formula L K X P P.frame_K_of_other_place _ hz independent_on_Z
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * P.frame_K_of_other_place / X.D P.frame_K_of_other_place := ⟨_, rfl⟩
    have hvs : P.val s = 1 := by rw [hs, ← h_forall_ideal_sheaf, h_ring_map_eval]
    have maximal_ideal_to_height_one_spectrum : P.to_fin_conversion s = 0 := by
      rw [hs, P.valuation_div_subtracts hM (mul_ne_zero (div_ne_zero rep_zero_witness hx0) norm_nonneg_z) hDz,
        hM L K P _ _ (div_ne_zero rep_zero_witness hx0) norm_nonneg_z, P.valuation_div_subtracts hM rep_zero_witness hx0, hxP, hz]
      linarith [hKP, h_valuation_power]
    have fiber_product_construction : (X.D x / x) ^ 2 * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [fiber_product_construction, P.ring_hom_preserves_pow_discriminant_height_main hC (Or.inr maximal_ideal_to_height_one_spectrum.ge), hvs, one_pow]
  · have hz := Q.valuation_uniformizer_val hC.h_val_surjective
    have norm_nonneg_z := Q.valuation_uniformizer_is_nonzero hC.h_val_surjective
    obtain ⟨hDz, h_valuation_power⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula Q hz
    have h_ring_map_eval := hC.residue_log_deriv L K X Q x hx0
    rw [hxQ] at h_ring_map_eval
    have independent_on_Z : Q.upper_tail_sup (-(X.K Q) - 1) (X.D x / x) := by
      rw [Q.iff_le_valuation (div_ne_zero rep_zero_witness hx0), Q.valuation_div_subtracts hM rep_zero_witness hx0, hxQ, h_spectral_bound]
      omega
    have h_forall_ideal_sheaf := hC.frame_eval_formula L K X Q Q.frame_K_of_other_place _ hz independent_on_Z
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * Q.frame_K_of_other_place / X.D Q.frame_K_of_other_place := ⟨_, rfl⟩
    have hvs : Q.val s = -1 := by
      rw [hs, ← h_forall_ideal_sheaf, h_ring_map_eval]
      push_cast
      ring
    have maximal_ideal_to_height_one_spectrum : Q.to_fin_conversion s = 0 := by
      rw [hs, Q.valuation_div_subtracts hM (mul_ne_zero (div_ne_zero rep_zero_witness hx0) norm_nonneg_z) hDz,
        hM L K Q _ _ (div_ne_zero rep_zero_witness hx0) norm_nonneg_z, Q.valuation_div_subtracts hM rep_zero_witness hx0, hxQ, hz]
      linarith [h_spectral_bound, h_valuation_power]
    have fiber_product_construction : (X.D x / x) ^ 2 * (Q.frame_K_of_other_place / X.D Q.frame_K_of_other_place) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [fiber_product_construction, Q.ring_hom_preserves_pow_discriminant_height_main hC (Or.inr maximal_ideal_to_height_one_spectrum.ge), hvs]
    norm_num

end galois_automorphism_special_places

theorem galois_norm_condition_implication_instance : lattice_axioms_to_two_point_galois_norm := by
  intro hC h_intro_assumption_3 L K _ _ _ _ X P Q hg hPQ
  obtain ⟨x, hxP, hxQ, hxR, hgen⟩ := hC.separating_element_exists L K P Q hg hPQ
  exact ⟨fun φ => galois_automorphism_special_places.gen_frame_properties hC h_intro_assumption_3 X P Q x hxP hxQ hxR hgen φ,
    galois_automorphism_special_places.existence_of_frame_element hC X P Q hg hPQ x hxP hxQ hxR⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
