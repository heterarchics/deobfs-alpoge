import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace divisor_valuation_existence

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem divisor_negativity_sum (D : divisor_data k F) (T : Finset (valuation_subring_data_reduced_basis_valuation k F))
    (hT : ∀ Q, D Q < 0 → Q ∈ T) : D.derivation_negativity_degree = ∑ Q ∈ T, max 0 (-D Q) := by
  unfold divisor_data.derivation_negativity_degree Finsupp.sum
  rw [← Finset.sum_filter_of_ne (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega))),
    ← Finset.sum_filter_of_ne (s := T) (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega)))]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h => ⟨hT Q h.2, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem non_algebraic_element_nonzero {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) : t ≠ 0 := by
  simpa using ht 0

private theorem exists_distinct_point_with_positive_valuation (hX : nonconstant_has_positive_valuation) (hM : valuation_multiplicative_reduced_basis_valuation) {t : F}
    (ht : ∀ c : k, t ≠ algebraMap k F c) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ∃ P' : valuation_subring_data_reduced_basis_valuation k F, ∃ s : F, P' ≠ P ∧ (∀ c : k, s ≠ algebraMap k F c) ∧ 0 < P'.to_fin_conversion s := by
  obtain ⟨P₁, h₁⟩ := hX k F t ht
  by_cases hP : P₁ = P
  · have hti : ∀ c : k, t⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply ht c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    obtain ⟨P₂, h₂⟩ := hX k F t⁻¹ hti
    refine ⟨P₂, t⁻¹, ?_, hti, h₂⟩
    rintro rfl
    subst hP
    rw [P₁.valuation_inv_negates hM (non_algebraic_element_nonzero ht)] at h₂
    omega
  · exact ⟨P₁, t, hP, ht, h₁⟩

private theorem exists_point_with_negative_valuation_and_universal_property (hS : approximation_with_one_extra_regular) (hN : valuation_ring_implies_base) (hX : nonconstant_has_positive_valuation)
    (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.to_fin_conversion x < 0 ∧
      ∀ P' : valuation_subring_data_reduced_basis_valuation k F, P' ≠ P → P'.upper_tail_sup 0 x := by
  obtain ⟨t, ht, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F)
  have htc : ∀ c : k, t ≠ algebraMap k F c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨P', s, hP', eval2_homogeneous_scaling_compatible_embedding_lifting, hs⟩ := exists_distinct_point_with_positive_valuation hX hM htc P
  have hs0 := non_algebraic_element_nonzero eval2_homogeneous_scaling_compatible_embedding_lifting
  obtain ⟨f, hf₁, hf₂⟩ := hS k F {P'} P (fun _ => s) (fun _ => P'.to_fin_conversion s + 1)
    (by simpa using hP'.symm)
  have bilinear_form_sub_left : P'.upper_tail_sup (P'.to_fin_conversion s + 1) (f - s) := hf₁ P' (Finset.mem_singleton_self P')
  have hfm : P'.upper_tail_sup (P'.to_fin_conversion s) f := by
    have := hA k F P' (P'.to_fin_conversion s) (f - s) s (P'.val_mono_valuation_algebraic_properties_3 (by omega) bilinear_form_sub_left) (Or.inr le_rfl)
    simpa using this
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c = 0 := P'.valuation_algebra_map_one_iff_zero hC (hc ▸ P'.val_mono_valuation_algebraic_properties_3 (by omega) hfm)
    subst hc0
    rw [map_zero] at hc
    rw [hc, zero_sub] at bilinear_form_sub_left
    have := P'.val_neg_valuation_algebraic_properties_3 hM bilinear_form_sub_left
    rw [neg_neg, P'.iff_le_valuation hs0] at this
    omega
  have hreg : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q ≠ P → Q.upper_tail_sup 0 f := by
    intro Q hQ
    by_cases hQ' : Q = P'
    · subst hQ'
      exact Q.val_mono_valuation_algebraic_properties_3 (by omega) hfm
    · exact hf₂ Q (by simpa using hQ') hQ
  refine ⟨f, hfc, ?_, hreg⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hN k F f fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      exact Or.inr (by omega)
    · exact hreg Q hQ
  exact hfc c hc

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem adjoin_degree_multiplicativity {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank F E * Module.finrank (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  let f := IsScalarTower.toAlgHom k F E
  have hL : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  rw [← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K f).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl), ← Module.finrank_mul_finrank K F E, mul_comm]

end divisor_valuation_existence

open divisor_valuation_existence in
theorem main_result_245 : prop_h_valuation_degree_to_finite_support := by
  intro hR hD hS morphism_evaluation_at_points hN hX hM hA hC h_integral k F E _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨x, hxc, hxP, hxr⟩ := exists_point_with_negative_valuation_and_universal_property hS hN hX hM hA hC P
  have hx0 := non_algebraic_element_nonzero hxc
  set x' := algebraMap F E x with hx'
  have h_continuous_6 : ∀ c : k, x' ≠ algebraMap k E c := by
    intro c h
    apply hxc c
    apply (algebraMap F E).injective
    rw [← hx', h, IsScalarTower.algebraMap_apply k F E]
  have h_log_height_nonneg := non_algebraic_element_nonzero h_continuous_6
  have v_le_bound_expr : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P ↔ Q.to_fin_conversion x' < 0 := by
    intro Q
    constructor
    · intro hQ
      have hxR : x ∉ P.R := by
        rw [h_integral k F P x, P.iff_le_valuation hx0]
        omega
      have h_mem_ring : x' ∉ Q.R := by
        intro h
        apply hxR
        rw [← hQ]
        exact ValuationSubring.mem_comap.mpr h
      rw [h_integral k E Q x', Q.iff_le_valuation h_log_height_nonneg] at h_mem_ring
      omega
    · intro hQ
      rw [hR k F E Q x hx0] at hQ
      by_contra kernel_nonzero
      have h1 := ((Q.restrict_2 F).iff_le_valuation hx0).mp (hxr _ kernel_nonzero)
      have h2 : (0 : ℤ) ≤ (Q.restricted_degree F : ℤ) * (Q.restrict_2 F).to_fin_conversion x := by positivity
      omega
  have hfin : {Q : valuation_subring_data_reduced_basis_valuation k E | Q.to_fin_conversion x' < 0}.Finite :=
    (morphism_evaluation_at_points k E x' h_log_height_nonneg).subset fun Q hQ => ne_of_lt hQ
  refine ⟨hfin.toFinset, fun Q => by simp [v_le_bound_expr], ?_⟩
  obtain ⟨-, nat_degree_bound_5⟩ := hD k F x hxc
  obtain ⟨-, h_deg_le_e⟩ := hD k E x' h_continuous_6
  have uniformizer_prop : (property_closed_under_division k x).derivation_negativity_degree = -P.to_fin_conversion x := by
    rw [divisor_negativity_sum _ {P} fun Q hQ => ?_]
    · rw [Finset.sum_singleton, valuation_agrees_with morphism_evaluation_at_points hx0]
      omega
    · rw [valuation_agrees_with morphism_evaluation_at_points hx0] at hQ
      by_contra kernel_nonzero
      have := (Q.iff_le_valuation hx0).mp (hxr Q (by simpa using kernel_nonzero))
      omega
  have h_mul_ne_zero : (property_closed_under_division k x').derivation_negativity_degree = (∑ Q ∈ hfin.toFinset, (Q.restricted_degree F : ℤ)) * -P.to_fin_conversion x := by
    rw [divisor_negativity_sum _ hfin.toFinset fun Q hQ => by
      rw [valuation_agrees_with morphism_evaluation_at_points h_log_height_nonneg] at hQ; simpa using hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q.to_fin_conversion x' < 0 := by simpa using hQ
    have hb : Q.restrict_2 F = P := (v_le_bound_expr Q).mpr hQ'
    have h := hR k F E Q x hx0
    rw [hb, ← hx'] at h
    rw [valuation_agrees_with morphism_evaluation_at_points h_log_height_nonneg, h]
    rw [h] at hQ'
    rw [max_eq_right (by linarith)]
    ring
  have hm : (0 : ℤ) < -P.to_fin_conversion x := by omega
  have h := h_mul_ne_zero
  have hfr := adjoin_degree_multiplicativity (k := k) (E := E) x
  rw [← hx'] at hfr
  rw [h_deg_le_e, hfr, Nat.cast_mul, ← nat_degree_bound_5, uniformizer_prop] at h
  have key : ((∑ Q ∈ hfin.toFinset, Q.restricted_degree F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by
    push_cast
    exact (mul_right_cancel₀ hm.ne' h).symm
  exact_mod_cast key

end bounded_height_framework.reduced_basis_valuation
