import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace poly_from_subset_coefficients

variable {Ω J : Type} [Field Ω] [Fintype J] {r : ℕ}

omit [Fintype J] in
theorem scaled_single_component (σ : Fin r ≃ J) (d : J → Ω) (a : Fin r → Ω) (j : J) :
    (∑ i, a i • d (σ i) • Pi.single (σ i) (1 : Ω) : J → Ω) j = a (σ.symm j) * d j := by
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have h : σ i ≠ j := fun h => hi (by simp [← h])
    simp [h.symm]
  · simp

theorem gauss_norm_of_scaled_basis (σ : Fin r ≃ J) (b : Valuation Ω ℝ≥0) (m : J → ℝ≥0) (d : J → Ω)
    (hm : ∀ j, m j ≠ 0) (hd : ∀ j, b (d j) = m j) :
    orthogonal_basis b (fun z : J → Ω => Finset.univ.sup fun j => b (z j) / m j)
      (fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) := by
  intro a
  simp only [scaled_single_component, map_mul, hd, mul_div_cancel_right₀ _ (hm _)]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ _)
  · have h := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using h

theorem span_G_is_top (σ : Fin r ≃ J) (d : J → Ω) (hd : ∀ j, d j ≠ 0) :
    Submodule.span Ω (Set.range fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : Pi.single j (z j) =
      (z j * (d j)⁻¹) • (d (σ (σ.symm j)) • Pi.single (σ (σ.symm j)) (1 : Ω)) := by
    rw [Equiv.apply_symm_apply, smul_smul, inv_mul_cancel_right₀ (hd j)]
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.symm j, rfl⟩)

theorem injective_nnreal {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : neg_log x = neg_log y) : x = y := by
  have h' : Real.log x = Real.log y := by simpa [neg_log] using h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h'
  exact_mod_cast this

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem generic_filter_finite_conj (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (p : ι → ring_hom_data L t → Prop) (h : ∀ j ∈ s, generic_valuation_property (p j)) :
    generic_valuation_property fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ j hj => by simp at hj⟩
  | insert j s hj ih =>
    obtain ⟨a, ha, hb⟩ := hA _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨a, ha, fun b hb' i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hb b hb').1
    · exact (hb b hb').2 i hi

end poly_from_subset_coefficients

theorem poly_from_subset_coefficients : prop_imp_chain_b := by
  intro hB L Ω _ _ _ t ht J _ l hl
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht (J → Ω) (J → Ω) (J → Ω)
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  choose c hc0 hcb using fun j b => (hl j).1 b
  have h_last_bound : ∀ j b, l j b ≠ 0 := fun j b => by
    rw [← hcb j b]; exact (Valuation.ne_zero_iff _).mpr (hc0 j b)
  choose witness_nat h_witness_50 using fun j => (hl j).2.1
  have : ∀ j, FiniteDimensional L⟮t⟯ (witness_nat j).1 := fun j => (witness_nat j).2
  let N : finite_intermediate_fields L t := ⟨⨆ j, (witness_nat j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have h_factorial_bound_2 : ∀ j, (witness_nat j).1 ≤ N.1 := fun j => le_iSup (fun j => (witness_nat j).1) j
  let e₀ : Fin (Fintype.card J) → J → Ω := fun i => (fun _ : J => (1 : Ω)) (σ i) • Pi.single (σ i) 1
  have h_extra_bound_10 : Submodule.span Ω (Set.range e₀) = ⊤ :=
    poly_from_subset_coefficients.span_G_is_top σ (fun _ : J => (1 : Ω)) fun _ => one_ne_zero
  have h_sum_eq_n : ∀ (a : Fin (Fintype.card J) → Ω) j, (∑ i, a i • e₀ i) j = a (σ.symm j) :=
      fun a j => by
    have h := poly_from_subset_coefficients.scaled_single_component σ (fun _ : J => (1 : Ω)) a j
    rw [mul_one] at h; exact h
  have h_c_prime_3 : ∀ j (b b' : ring_hom_data L t), ring_hom_data.equivalent_characters N b b' → l j b = l j b' := fun j b b' h =>
    poly_from_subset_coefficients.injective_nnreal (h_last_bound j b) (h_last_bound j b') (h_witness_50 j b b' fun a ha => h a (h_factorial_bound_2 j ha))
  have normalized_cross_term : admissible_norm (const_map_witt_vector_valuation_filtration_2 l) (⊤ : Submodule Ω (J → Ω)) := by
    refine ⟨fun b => ⟨_, _, poly_from_subset_coefficients.span_G_is_top σ (fun j => c j b) fun j => hc0 j b,
      poly_from_subset_coefficients.gauss_norm_of_scaled_basis σ b.1 (fun j => l j b) (fun j => c j b) (fun j => h_last_bound j b) fun j => hcb j b⟩,
      N, _, e₀, h_extra_bound_10, ?_, ?_⟩
    · intro γ b b' alg_hom_result a
      have hs : ring_hom_data.equivalent_characters N b b' := fun x hx => by
        rw [alg_hom_result x]; congr 1; exact (γ.commutes ⟨x, hx⟩).symm
      have hl' : ∀ j, l j b' = l j b := fun j => (h_c_prime_3 j b b' hs).symm
      show (Finset.univ.sup fun j => b'.1 ((∑ i, a i • e₀ i) j) / l j b') =
        Finset.univ.sup fun j => b.1 ((∑ i, γ (a i) • e₀ i) j) / l j b
      have h_trans_bound : ∀ x, b'.1 x = b.1 (γ x) := alg_hom_result
      simp only [h_sum_eq_n, h_trans_bound, hl']
    · obtain ⟨a, ha, hab⟩ := poly_from_subset_coefficients.generic_filter_finite_conj hM.both Finset.univ (fun j b => neg_log (l j b) = 0)
        fun j _ => (hl j).2.2
      refine ⟨a, ha, fun b hb => ?_⟩
      have h1 : ∀ j, l j b = 1 := fun j =>
        poly_from_subset_coefficients.injective_nnreal (h_last_bound j b) one_ne_zero ((hab b hb j (Finset.mem_univ j)).trans valuation_one_eq_zero_reduced_basis_valuation.symm)
      exact poly_from_subset_coefficients.gauss_norm_of_scaled_basis σ b.1 (fun j => l j b) (fun _ => 1) (fun j => h_last_bound j b) fun j => by simp [h1]
  refine ⟨normalized_cross_term, ?_⟩
  have hli : LinearIndependent Ω e₀ := by
    have h : e₀ = fun i => Pi.basisFun Ω J (σ i) := by funext i; simp [e₀]
    rw [h]; exact (Pi.basisFun Ω J).linearIndependent.comp _ σ.injective
  obtain ⟨-, total_coeff_degree, -⟩ := hD.basis (const_map_witt_vector_valuation_filtration_2 l) _ e₀ (by rw [h_extra_bound_10]; exact normalized_cross_term) hli
  rw [h_extra_bound_10] at total_coeff_degree
  have hvol : ∀ b : ring_hom_data L t, neg_log (atom_2 Ω (const_map_witt_vector_valuation_filtration_2 l b) e₀) = -∑ j, neg_log (l j b) := by
    intro b
    have h_witness_3 := poly_from_subset_coefficients.gauss_norm_of_scaled_basis σ b.1 (fun j => l j b) (fun j => c j b) (fun j => h_last_bound j b)
      fun j => hcb j b
    have h := (hB.2.norm Ω (J → Ω) (J → Ω) b.1).det_divided_formula _ _ _
      (Matrix.diagonal fun i => (c (σ i) b)⁻¹) h_witness_3
    have he : (fun i => ∑ k, Matrix.diagonal (fun i => (c (σ i) b)⁻¹) i k •
        (fun j => c j b) (σ k) • Pi.single (σ k) (1 : Ω)) = e₀ := by
      funext i
      simp [Matrix.diagonal_apply, smul_smul, inv_mul_cancel₀ (hc0 _ b), e₀]
    rw [he] at h
    have h' : atom_2 Ω (const_map_witt_vector_valuation_filtration_2 l b) e₀ = b.1 (Matrix.diagonal fun i => (c (σ i) b)⁻¹).det := h
    rw [h', Matrix.det_diagonal, map_prod, valuation_finset_prod_reduced_basis_valuation _ _ fun i _ => by
      rw [map_inv₀, hcb]; exact inv_ne_zero (h_last_bound _ b)]
    simp only [map_inv₀, hcb, valuation_inv_reduced_basis_valuation, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ (fun j => neg_log (l j b))]
  have h_sum_elim_eq_2 : (fun b => neg_log (atom_2 Ω (const_map_witt_vector_valuation_filtration_2 l b) e₀)) = (-1 : ℝ) • ∑ j, fun b => neg_log (l j b) := by
    funext b; simp [hvol b, Finset.sum_apply]
  obtain ⟨hs, hsum⟩ := hM.integral_axioms_2.growth_bound_finset_sum hM.both Finset.univ (fun j b => neg_log (l j b)) fun j _ => (hl j).2
  rw [total_coeff_degree, h_sum_elim_eq_2, hM.integral_axioms_2.smul _ _ hs, hsum]
  ring

end bounded_height_framework.scheme_height_bounds.integral_element_structure
