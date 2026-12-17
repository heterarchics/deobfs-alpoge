module
public import Proofs.derivation_height_nonvanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.master_implication_to
open Module bounded_height_framework.V.algebraic_independence_bounding

private theorem mv_poly_unit_to_univariate {m : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0)
    (hb : bounded_height_number_field_structure m H) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ m ∧
      ∀ (E : Type) [CommRing E] (t : E),
        MvPolynomial.aeval (fun _ : Unit => t) H = Polynomial.aeval t p := by
  refine ⟨MvPolynomial.uniqueAlgEquiv ℤ Unit H,
    fun h => hH ((MvPolynomial.uniqueAlgEquiv ℤ Unit).injective (by rw [map_zero]; exact h)), ?_,
    fun E _ t => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h0
    have hn' := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h0)
    simp only [Finsupp.sum_single_index] at hn'
    exact absurd (hn'.trans hb.1) (not_le.2 hn)
  · have h : (Polynomial.aeval t).comp (MvPolynomial.uniqueAlgEquiv ℤ Unit).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => t) :=
      MvPolynomial.algHom_ext fun _ => by simp
    exact (AlgHom.congr_fun h H).symm

private theorem integral_element_degree_bound_galois_valuation_integral_bounds {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
    {m : ℕ} {t : E} (ht : bounded_algebraic_dependence m fun _ : Unit => t) :
    IsIntegral k t ∧ finrank k (IntermediateField.adjoin k {t}) ≤ m := by
  obtain ⟨H, h_alg_indep_apply, hb, hz⟩ := ht
  obtain ⟨p, hp0, hpd, homogeneous_form_eval_diophantine_approximation_main_2⟩ := mv_poly_unit_to_univariate h_alg_indep_apply hb
  set q := p.map (algebraMap ℤ k)
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 hp0
  have hqt : Polynomial.aeval t q = 0 := by rw [Polynomial.aeval_map_algebraMap, ← homogeneous_form_eval_diophantine_approximation_main_2, hz]
  have hint : IsIntegral k t := IsAlgebraic.isIntegral ⟨q, zero_character_bounded_denominator, hqt⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k t zero_character_bounded_denominator hqt)).trans
    (Polynomial.natDegree_map_le.trans hpd)

theorem adjoin_finite_dimensional_bound_galois_valuation_integral_bounds {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {e : ℕ}
    {V : Finset E} (hV : bounded_finset_derivation_height_main e V) :
    FiniteDimensional k (IntermediateField.adjoin k (V : Set E)) ∧
      finrank k (IntermediateField.adjoin k (V : Set E)) ≤ e ^ e := by
  classical
  have key : ∀ s : Finset E, s ⊆ V → FiniteDimensional k (IntermediateField.adjoin k (s : Set E)) ∧
      finrank k (IntermediateField.adjoin k (s : Set E)) ≤ e ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.coe_empty, IntermediateField.adjoin_empty]
      exact ⟨inferInstance, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨hfin, hle⟩ := ih ((Finset.subset_insert a s).trans hs)
      obtain ⟨hint, total_coeff_degree⟩ :=
        integral_element_degree_bound_galois_valuation_integral_bounds (k := k) (hV.2 a (hs (Finset.mem_insert_self a s)))
      have heq : IntermediateField.adjoin k ((insert a s : Finset E) : Set E) =
          IntermediateField.adjoin k {a} ⊔ IntermediateField.adjoin k (s : Set E) := by
        rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union]
      have : FiniteDimensional k (IntermediateField.adjoin k {a}) :=
        IntermediateField.adjoin.finiteDimensional hint
      rw [heq, Finset.card_insert_of_notMem ha, pow_succ']
      exact ⟨inferInstance, (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul total_coeff_degree hle)⟩
  obtain ⟨hfin, hle⟩ := key V subset_rfl
  refine ⟨hfin, hle.trans ?_⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [Nat.le_zero.1 hV.1]
  · exact Nat.pow_le_pow_right he hV.1

theorem sup_finite_dimensional_product_bound {k E : Type} [Field k] [Field E] [Algebra k E] (F F' : IntermediateField k E)
    [FiniteDimensional k F] [FiniteDimensional k F'] :
    FiniteDimensional k (F ⊔ F' : IntermediateField k E) ∧
      finrank k (F ⊔ F' : IntermediateField k E) ≤ finrank k F * finrank k F' :=
  ⟨inferInstance, IntermediateField.finrank_sup_le F F'⟩

theorem finrank_bound_from_condition {S : number_field_setup} {g : ℕ} {θ : S.k} (h : S.setup_satisfies_conditions g θ) : finrank ℚ S.k ≤ g := by
  obtain ⟨_, ⟨htop, ⟨μ, hμ0, mu_factor, mu_property_x⟩, -⟩, -⟩ := h
  rw [← IntermediateField.finrank_top', ← htop]
  exact (integral_element_degree_bound_galois_valuation_integral_bounds (k := ℚ) ⟨μ, hμ0, mu_factor, mu_property_x⟩).2

end valuation_height_bounds_4.derivation_height_main.master_implication_to
