import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

section Helpers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem polynomial_eval_zero_is_zero (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 0 = 0 := by
  have h_set_eq_singleton : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  have hnot : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  rw [h_set_eq_singleton, Nat.sSup_of_not_bddAbove hnot]
  simp

private theorem coeff_eq_x (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) (i : ℤ) :
    (P.transition_sum_vanishes z f).coeff i = P.basis_enum z i f := by
  have h : (Function.support fun i => P.basis_enum z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.to_fin_conversion f, ?_⟩).isPWO
    intro i hi
    by_contra hlt
    exact hi (by simp [valuation_subring_data_reduced_basis_valuation.basis_enum, lt_of_not_ge hlt])
  simp [valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes, h]

private theorem order_equals_polynomial_valuation [alg_closed_char_zero_with_transcendental_ext k F] (hmul : valuation_multiplicative_reduced_basis_valuation) (hconst : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F)
    (z : F) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.transition_sum_vanishes z f) {f : F} (hf : f ≠ 0) :
    (φ f).order = P.to_fin_conversion f := by
  have low : ∀ g : F, g ≠ 0 → P.to_fin_conversion g ≤ (φ g).order := by
    intro g hg
    have kernel_nonzero : φ g ≠ 0 := (map_ne_zero φ).mpr hg
    by_contra hlt
    push Not at hlt
    have hc : (φ g).coeff (φ g).order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp kernel_nonzero
    have h_deg : ∀ i, (φ g).coeff i = P.basis_enum z i g := fun i => by rw [hφ g, coeff_eq_x]
    rw [h_deg] at hc
    exact hc (by simp [valuation_subring_data_reduced_basis_valuation.basis_enum, hlt])
  have hsum : P.to_fin_conversion f + P.to_fin_conversion f⁻¹ = 0 := by
    rw [← hmul k F P f f⁻¹ hf (inv_ne_zero hf), mul_inv_cancel₀ hf, ← map_one (algebraMap k F)]
    exact hconst k F P 1 one_ne_zero
  have horder : (φ f).order + (φ f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero φ).mpr hf) ((map_ne_zero φ).mpr (inv_ne_zero hf)),
      ← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one]
  have h1 := low f hf
  have h2 := low f⁻¹ (inv_ne_zero hf)
  omega

private def derivation_k_from_derivation_z {E : Type} [Field E] [Algebra k E] (A : Derivation ℤ E E)
    (h : ∀ c : k, A (algebraMap k E c) = 0) : Derivation k E E where
  toFun := A
  map_add' := A.map_add
  map_smul' c e := by
    simp only [RingHom.id_apply, Algebra.smul_def, A.leibniz, h, Algebra.algebraMap_self,
      mul_zero, add_zero]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

end Helpers

section Local

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]

private theorem k_function_decomposition (hmul : valuation_multiplicative_reduced_basis_valuation) (hconst : valuation_trivial_on_base_reduced_basis_valuation) (hmem : valuation_ring_characterization_reduced_basis_valuation)
    (h_val_surj_basis : valuation_surjective_reduced_basis_valuation) (h_diff_det_hyp : valuation_compatibility_with_extension) (h_frame_formula : frame_K_formula) (exp_nilpotent_intertiner : uniformizer_embedding_laurent)
    (homogeneous_poly_deriv_at_zero : derivation_coefficient_formula_reduced_basis_valuation) (frame_k_f : Frame k F) (h_frame_e : Frame k E)
    (hD : ∀ f : F, h_frame_e.D (algebraMap F E f) = algebraMap F E (frame_k_f.D f)) (Q : valuation_subring_data_reduced_basis_valuation k E) :
    h_frame_e.K Q = (Q.restricted_degree F : ℤ) * frame_k_f.K (Q.restrict_2 F) + Q.restricted_degree F - 1 := by
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := F)
  obtain ⟨t, ht⟩ := h_val_surj_basis k F (Q.restrict_2 F)
  obtain ⟨w, hw⟩ := h_val_surj_basis k E Q
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    rw [polynomial_eval_zero_is_zero] at ht
    exact zero_ne_one ht
  have hte : Q.to_fin_conversion (algebraMap F E t) = Q.restricted_degree F := by rw [h_diff_det_hyp k F E Q t height_of_finite_family_nonneg, ht, mul_one]
  have hpos : 0 < (Q.restricted_degree F : ℤ) := by
    have hsum : (Q.restrict_2 F).to_fin_conversion t + (Q.restrict_2 F).to_fin_conversion t⁻¹ = 0 := by
      rw [← hmul k F _ t t⁻¹ height_of_finite_family_nonneg (inv_ne_zero height_of_finite_family_nonneg), mul_inv_cancel₀ height_of_finite_family_nonneg,
        ← map_one (algebraMap k F)]
      exact hconst k F _ 1 one_ne_zero
    have hinv : Q.to_fin_conversion (algebraMap F E t⁻¹) = -(Q.restricted_degree F : ℤ) := by
      rw [h_diff_det_hyp k F E Q t⁻¹ (inv_ne_zero height_of_finite_family_nonneg)]
      have h1 : (Q.restrict_2 F).to_fin_conversion t⁻¹ = -1 := by linarith
      rw [h1]
      ring
    have h_t_not_vanishing : t⁻¹ ∉ (Q.restrict_2 F).R := by
      rw [hmem k F _ t⁻¹]
      rintro (h | h)
      · exact inv_ne_zero height_of_finite_family_nonneg h
      · linarith
    have h_not_pure : ¬ Q.upper_tail_sup 0 (algebraMap F E t⁻¹) := by
      rw [← hmem k E Q]
      exact fun h => h_t_not_vanishing (ValuationSubring.mem_comap.mpr h)
    simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, not_or, not_le] at h_not_pure
    linarith [h_not_pure.2]
  obtain ⟨φ, hφ, -⟩ := exp_nilpotent_intertiner k E Q w hw
  have h_deg : ∀ f i, (φ f).coeff i = Q.basis_enum w i f := fun f i => by rw [hφ, coeff_eq_x]
  have hb : ∀ c : k, (h_frame_e.D.restrictScalars ℤ) (algebraMap k E c) =
      algebraMap k E ((0 : Derivation ℤ k k) c) := by
    intro c
    simp
  have group_convolution_form : ∀ (f : E) (i : ℤ), Q.basis_enum w i (h_frame_e.D f) =
      ∑ j ∈ Finset.Icc (Q.to_fin_conversion (h_frame_e.D w)) (i + 1 - Q.to_fin_conversion f),
        Q.basis_enum w j (h_frame_e.D w) * ((i - j + 1 : ℤ) : k) * Q.basis_enum w (i - j + 1) f := by
    intro f i
    have h := (homogeneous_poly_deriv_at_zero k E Q w (h_frame_e.D.restrictScalars ℤ) 0 hw hb).2 f i
    simpa only [Derivation.restrictScalars_apply, Derivation.zero_apply, zero_add] using h
  have h_denominator_bound : h_frame_e.D w ≠ 0 := by
    intro h0
    have cubic_diophantine_bound_for_helper_fn : ∀ i, (φ (h_frame_e.D h_frame_e.x)).coeff i = 0 := by
      intro i
      rw [h_deg, group_convolution_form, h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← h_deg, map_zero, HahnSeries.coeff_zero, zero_mul, zero_mul]
    have h1 : φ (h_frame_e.D h_frame_e.x) = 0 := HahnSeries.ext (funext cubic_diophantine_bound_for_helper_fn)
    rw [h_frame_e.hD, map_one] at h1
    exact one_ne_zero h1
  have hlead : ∀ f : E, f ≠ 0 → Q.basis_enum w (Q.to_fin_conversion f) f ≠ 0 := by
    intro f hf
    rw [← h_deg, ← order_equals_polynomial_valuation hmul hconst Q w φ hφ hf]
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hf)
  have algebra_map_ne_zero : algebraMap F E t ≠ 0 := (map_ne_zero _).mpr height_of_finite_family_nonneg
  have ideal_restriction_norm_bound : ∀ i < Q.to_fin_conversion (h_frame_e.D w) + Q.restricted_degree F - 1, Q.basis_enum w i (h_frame_e.D (algebraMap F E t)) = 0 := by
    intro i hi
    rw [group_convolution_form, hte, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hat : Q.basis_enum w (Q.to_fin_conversion (h_frame_e.D w) + Q.restricted_degree F - 1) (h_frame_e.D (algebraMap F E t)) ≠ 0 := by
    rw [group_convolution_form, hte, show Q.to_fin_conversion (h_frame_e.D w) + (Q.restricted_degree F : ℤ) - 1 + 1 - Q.restricted_degree F = Q.to_fin_conversion (h_frame_e.D w) by ring,
      Finset.Icc_self, Finset.sum_singleton,
      show Q.to_fin_conversion (h_frame_e.D w) + (Q.restricted_degree F : ℤ) - 1 - Q.to_fin_conversion (h_frame_e.D w) + 1 = Q.restricted_degree F by ring]
    refine mul_ne_zero (mul_ne_zero (hlead _ h_denominator_bound) ?_) ?_
    · have kernel_nonzero : Q.restricted_degree F ≠ 0 := by omega
      exact_mod_cast kernel_nonzero
    · rw [← hte]
      exact hlead _ algebra_map_ne_zero
  have valuation_subring_integral_2 : h_frame_e.D (algebraMap F E t) ≠ 0 := by
    intro h0
    rw [h0, ← h_deg, map_zero, HahnSeries.coeff_zero] at hat
    exact hat rfl
  have h_add_order_eq_2 : Q.to_fin_conversion (h_frame_e.D (algebraMap F E t)) = Q.to_fin_conversion (h_frame_e.D w) + Q.restricted_degree F - 1 := by
    rw [← order_equals_polynomial_valuation hmul hconst Q w φ hφ valuation_subring_integral_2]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rwa [h_deg])) ?_
    by_contra hlt
    push Not at hlt
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr valuation_subring_integral_2)
      (by rw [h_deg]; exact ideal_restriction_norm_bound _ hlt)
  have h_di_zero : frame_k_f.D t ≠ 0 := fun h => valuation_subring_integral_2 (by rw [hD, h, map_zero])
  have h_base_change_eq_2 : Q.to_fin_conversion (h_frame_e.D (algebraMap F E t)) = Q.restricted_degree F * (Q.restrict_2 F).to_fin_conversion (frame_k_f.D t) := by
    rw [hD]
    exact h_diff_det_hyp k F E Q _ h_di_zero
  rw [h_frame_formula k E h_frame_e Q w hw, h_frame_formula k F frame_k_f _ t ht]
  linear_combination h_add_order_eq_2 - h_base_change_eq_2

end Local

theorem opaque_sixteen_hypothesis_implication : prop_l_sixteen_hypothesis_implication_chain := by
  intro hsum h_diff_det_hyp degree_map_preserved h_frame_formula hframe group_morphism_eq_of_hom_eq _ h_exp_bound_8 h_morphism_7 hmul _ hconst hmem h_val_surj_basis _ k F E
    _ _ _ _ _ _ _ _ _ _
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, rep_zero_witness⟩ := hframe k F x hxc
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨A, hA, -⟩ := group_morphism_eq_of_hom_eq F E (D.restrictScalars ℤ)
  have integral_sq_bound : ∀ c : k, A (algebraMap k E c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F E, hA]
    simp
  let frame_k_f : Frame k F := ⟨x, D, rep_zero_witness⟩
  let h_frame_e : Frame k E := ⟨algebraMap F E x, derivation_k_from_derivation_z A integral_sq_bound, by
    change A (algebraMap F E x) = 1
    rw [hA, Derivation.restrictScalars_apply, rep_zero_witness, map_one]⟩
  have hD : ∀ f : F, h_frame_e.D (algebraMap F E f) = algebraMap F E (frame_k_f.D f) := fun f => hA f
  have hloc : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, h_frame_e.K Q = (Q.restricted_degree F : ℤ) * frame_k_f.K (Q.restrict_2 F) + Q.restricted_degree F - 1 :=
    k_function_decomposition hmul hconst hmem h_val_surj_basis h_diff_det_hyp h_frame_formula h_morphism_7 h_exp_bound_8 frame_k_f h_frame_e hD
  choose T hT log_norm_bound_2 using fun P : valuation_subring_data_reduced_basis_valuation k F => hsum k F E P
  have hU : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q ∉ frame_k_f.K.support.biUnion T → frame_k_f.K (Q.restrict_2 F) = 0 := by
    intro Q hQ
    by_contra h
    exact hQ (Finset.mem_biUnion.mpr ⟨_, Finsupp.mem_support_iff.mpr h, (hT _ Q).mp rfl⟩)
  refine ⟨h_frame_e.K.support ∪ frame_k_f.K.support.biUnion T, fun Q hQ => ?_, ?_⟩
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hQ
    have h := hloc Q
    rw [hQ.1, hU Q hQ.2] at h
    omega
  · have h_deg_le_e : h_frame_e.K.degree_2 = ∑ Q ∈ h_frame_e.K.support ∪ frame_k_f.K.support.biUnion T, h_frame_e.K Q :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)
    have nat_degree_bound_5 : frame_k_f.K.degree_2 = ∑ P ∈ frame_k_f.K.support, frame_k_f.K P := rfl
    rw [Finset.sum_congr rfl (fun Q _ => hloc Q)] at h_deg_le_e
    simp only [add_sub_assoc] at h_deg_le_e
    rw [Finset.sum_add_distrib] at h_deg_le_e
    have hdisj : Set.PairwiseDisjoint (frame_k_f.K.support : Set (valuation_subring_data_reduced_basis_valuation k F)) T := by
      intro P _ P' _ kernel_nonzero
      exact Finset.disjoint_left.mpr fun Q h1 h2 =>
        kernel_nonzero (((hT P Q).mpr h1).symm.trans ((hT P' Q).mpr h2))
    have log_bound_2 : ∑ Q ∈ h_frame_e.K.support ∪ frame_k_f.K.support.biUnion T,
        (Q.restricted_degree F : ℤ) * frame_k_f.K (Q.restrict_2 F) = Module.finrank F E * frame_k_f.K.degree_2 := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hQ => by rw [hU Q hQ, mul_zero]), Finset.sum_biUnion hdisj, nat_degree_bound_5, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [(hT P Q).mpr hQ] :
          ∀ Q ∈ T P, (Q.restricted_degree F : ℤ) * frame_k_f.K (Q.restrict_2 F) = (Q.restricted_degree F : ℤ) * frame_k_f.K P),
        ← Finset.sum_mul, ← Nat.cast_sum, log_norm_bound_2 P]
    linear_combination -degree_map_preserved k E h_frame_e + h_deg_le_e + log_bound_2 + (Module.finrank F E : ℤ) * degree_map_preserved k F frame_k_f

end bounded_height_framework.reduced_basis_valuation
