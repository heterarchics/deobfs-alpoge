import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

section Transport

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]

omit [alg_closed_char_zero_with_transcendental_ext k E] in
private theorem galois_action_preserves_invariant (Q : valuation_subring_data_reduced_basis_valuation k E) (σ : E ≃ₐ[F] E) :
    (Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv (k := k) σ)).restrict_2 F = Q.restrict_2 F := by
  apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
  ext a
  simp [valuation_subring_data_reduced_basis_valuation.restrict_2, valuation_subring_data_reduced_basis_valuation.map_3, FieldIsomorphism.alg_equiv_to_composite_equiv, ValuationSubring.mem_comap]

omit [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem galois_action_inverse_composition_reduced_basis_valuation (Q : valuation_subring_data_reduced_basis_valuation k E) (σ : E ≃ₐ[F] E) :
    (Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv (k := k) σ.symm)).map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) = Q := by
  apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
  ext a
  simp [valuation_subring_data_reduced_basis_valuation.map_3, FieldIsomorphism.alg_equiv_to_composite_equiv, ValuationSubring.mem_comap]

omit [Algebra k F] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem valuation_product_equals_sum (hM : valuation_multiplicative_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k E) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : Q.to_fin_conversion (∏ i ∈ s, g i) = ∑ i ∈ s, Q.to_fin_conversion (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Q.height_one_valuation_one hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k E Q _ _ (hg j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

end Transport

theorem prop_m_implication_chain_reduced_basis_valuation : prop_m_ten_hypothesis_implication_chain := by
  intro h_intro_16 h_extra_59 h_intro_87 h_symplectic_invariance h_valuation_norm_2 hM hA _ theta_spanning k F E _ _ _ _ _ _ _ _ _ _ _ Q Q' hQ
  by_contra kernel_nonzero
  simp only [not_exists] at kernel_nonzero
  let orbit_action : Finset (valuation_subring_data_reduced_basis_valuation k E) :=
    Finset.univ.image fun σ : E ≃ₐ[F] E => Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ)
  have hmem : ∀ σ : E ≃ₐ[F] E, Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) ∈ orbit_action :=
    fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hbelow : ∀ R ∈ orbit_action, R.restrict_2 F = Q.restrict_2 F := by
    intro R hR
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hR
    exact galois_action_preserves_invariant Q σ
  have h_not_in_orbit : Q' ∉ orbit_action := by
    intro h
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
    exact kernel_nonzero σ hσ
  obtain ⟨S, hS, -⟩ := h_intro_16 k F E (Q.restrict_2 F)
  obtain ⟨f, hf⟩ := h_intro_87 k E S (fun R => if R ∈ orbit_action then 1 else 0) (fun _ => 1)
  have upper_tail_sup_5 : ∀ R ∈ orbit_action, R.upper_tail_sup 1 (f - 1) := fun R hR => by
    simpa [hR] using hf R ((hS R).1 (hbelow R hR))
  have h_upper_tail_sup_13 : Q'.upper_tail_sup 1 f := by simpa [h_not_in_orbit] using hf Q' ((hS Q').1 hQ.symm)
  have h_upper_tail_sup_12 : ∀ R, R.restrict_2 F = Q.restrict_2 F → R ∉ orbit_action → R.upper_tail_sup 1 f := fun R hR hR' => by
    simpa [hR'] using hf R ((hS R).1 hR)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h0
    rcases upper_tail_sup_5 _ (hmem 1) with h | h
    · rw [h0] at h
      norm_num at h
    · rw [h0, zero_sub, valuation_subring_data_reduced_basis_valuation.valuation_neg_symmetry _ hM, valuation_subring_data_reduced_basis_valuation.height_one_valuation_one _ hM] at h
      omega
  have hR1 : ∀ R : valuation_subring_data_reduced_basis_valuation k E, R.upper_tail_sup 0 (1 : E) := fun R => Or.inr (by rw [R.height_one_valuation_one hM])
  have h_submodule_zero_2 : ∀ R ∈ orbit_action, R.to_fin_conversion f = 0 := by
    intro R hR
    have h0 : R.upper_tail_sup 0 f := by
      have := hA k E R 0 _ _ (R.val_mono_valuation_algebraic_properties_3 (by norm_num) (upper_tail_sup_5 R hR)) (hR1 R)
      rwa [sub_add_cancel] at this
    have k_nonneg : 0 ≤ R.to_fin_conversion f := h0.resolve_left rational_in_zmultiples_implies_zero
    by_contra h_measure_bound
    have h1 : R.upper_tail_sup 1 f := Or.inr (by omega)
    have h2 := R.val_sub_valuation_algebraic_properties_3 hM hA h1 (upper_tail_sup_5 R hR)
    rw [sub_sub_cancel] at h2
    rcases h2 with h | h
    · exact one_ne_zero h
    · rw [R.height_one_valuation_one hM] at h
      omega
  have hg_witness : ∀ R : valuation_subring_data_reduced_basis_valuation k E, R.restrict_2 F = Q.restrict_2 F → 0 ≤ R.to_fin_conversion f := by
    intro R hR
    by_cases h_val_zero : R ∈ orbit_action
    · rw [h_submodule_zero_2 R h_val_zero]
    · have := (h_upper_tail_sup_12 R hR h_val_zero).resolve_left rational_in_zmultiples_implies_zero
      omega
  have valuation_bound_submodule_2 : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr rational_in_zmultiples_implies_zero
  obtain ⟨S', hS', hPN⟩ := h_valuation_norm_2 k F E (Q.restrict_2 F) f rational_in_zmultiples_implies_zero
  have hq_inv : 1 ≤ (Q.restrict_2 F).to_fin_conversion (Algebra.norm F f) := by
    rw [hPN]
    calc (1 : ℤ) ≤ Q'.to_fin_conversion f := h_upper_tail_sup_13.resolve_left rational_in_zmultiples_implies_zero
      _ ≤ ∑ R ∈ S', R.to_fin_conversion f :=
        Finset.single_le_sum (f := fun R => R.to_fin_conversion f) (fun R hR => hg_witness R ((hS' R).2 hR))
          ((hS' Q').1 hQ.symm)
  have h_sign_map : Q.to_fin_conversion (algebraMap F E (Algebra.norm F f)) = 0 := by
    rw [Algebra.norm_eq_prod_automorphisms, valuation_product_equals_sum hM Q _ _ fun σ _ => (map_ne_zero σ).mpr rational_in_zmultiples_implies_zero]
    apply Finset.sum_eq_zero
    intro σ _
    have h := (h_symplectic_invariance k E E (FieldIsomorphism.alg_equiv_to_composite_equiv σ) (Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ.symm)) f).1
    rw [galois_action_inverse_composition_reduced_basis_valuation] at h
    have hσ : (FieldIsomorphism.alg_equiv_to_composite_equiv (k := k) σ).σ f = σ f := rfl
    rw [hσ] at h
    rw [h]
    exact h_submodule_zero_2 _ (hmem σ.symm)
  have h_diff_det_hyp : Q.restricted_degree F ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ (Q.restrict_2 F).R := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact (Q.restrict_2 F).ne_top (eq_top_iff.mpr fun a _ => h a)
    have hPa : ¬ (Q.restrict_2 F).upper_tail_sup 0 a := fun h => ha ((theta_spanning k F _ a).2 h)
    have ha0 : a ≠ 0 := fun h => hPa (Or.inl h)
    have hQa : ¬ Q.upper_tail_sup 0 (algebraMap F E a) :=
      fun h => ha (ValuationSubring.mem_comap.mpr ((theta_spanning k E Q _).2 h))
    have h2 := h_extra_59 k F E Q a ha0
    rw [h0] at h2
    exact hQa (Or.inr (by simp at h2; omega))
  rw [h_extra_59 k F E Q _ valuation_bound_submodule_2] at h_sign_map
  have h1 : (1 : ℤ) ≤ Q.restricted_degree F := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_diff_det_hyp
  nlinarith

end bounded_height_framework.reduced_basis_valuation
