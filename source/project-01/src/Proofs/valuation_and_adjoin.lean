import Mathlib
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_adjoin_evaluation
variable {L : Type} [Field L] {O : ValuationSubring L} {p m : ℕ}

theorem lam_ge_1 {x : L} (x0 : x ≠ 0) (h : x⁻¹ ∈ O) : 1 ≤ O.valuation x := by
  rwa [← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 x0))] at h

theorem stab_sup_pi {u τ : Fin p → L} {J f : L} (u0 : ∀ j, u j ≠ 0) (eisenstein_lambert_series : J ≠ 0) (pair_zero_eq_eq : f ≠ 0) (h_intro_68 : ∀ j, τ j ≠ 0)
    (hu : ∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) (hg : ∀ i : Option (Fin p), f * i.elim 1 τ / J ^ m ∈ O) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)) :
    1 ≤ O.valuation (Sum.elim (fun i : Option (Fin p) => ((∏ i, (u i)⁻¹) * J) ^ m / f / i.elim 1 τ)
      (fun o : Option (Fin p ⊕ Fin p) => o.elim (1 : L)⁻¹ (Sum.elim u fun i => (u i)⁻¹)) k) := by
  rcases k with i | _ | i | i
  · have t : i.elim 1 τ ≠ 0 := by cases i; exacts [one_ne_zero, h_intro_68 _]
    have P : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => u0 j
    rw [Sum.elim_inl, Finset.prod_inv_distrib]
    refine lam_ge_1 (div_ne_zero (div_ne_zero (pow_ne_zero _ (mul_ne_zero (inv_ne_zero P) eisenstein_lambert_series)) pair_zero_eq_eq) t) ?_
    convert mul_mem (hg i) (pow_mem (prod_mem fun j (_ : j ∈ Finset.univ) => (hu j).1) m) using 1
    rw [mul_pow, inv_pow]
    field_simp
  · simp
  · exact lam_ge_1 (u0 i) (hu i).2
  · exact lam_ge_1 (inv_ne_zero (u0 i)) ((inv_inv (u i)).symm ▸ (hu i).1)

theorem image_of_e_as_finset [CharZero L] {τ : Fin p → L} (h : AlgebraicIndependent ℚ τ) (P : MvPolynomial (Fin p) ℤ) (e : MvPolynomial.aeval τ P = 0) : P = 0 :=
  algebraicIndependent_iff.1 (h.restrictScalars (algebraMap ℤ ℚ).injective_int) P e

theorem ev {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
    (j : K →ₐ[k] L) (η : σ → K) (q : σ → k) (P : MvPolynomial σ k) :
    MvPolynomial.aeval (j ∘ η) (MvPolynomial.map (algebraMap k F) P) = j (MvPolynomial.aeval η P) ∧
      MvPolynomial.eval (algebraMap k F ∘ q) (MvPolynomial.map (algebraMap k F) P) = algebraMap k F (MvPolynomial.eval q P) :=
  ⟨by rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.comp_aeval_apply]; rfl, by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, MvPolynomial.aeval_algebraMap_apply]; rfl⟩

theorem top {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
    (j : K →ₐ[k] L) (η : σ → K) (h : IntermediateField.adjoin k (Set.range η) = ⊤) (hj : IntermediateField.adjoin F (Set.range j) = ⊤) :
    IntermediateField.adjoin F (Set.range (j ∘ η)) = ⊤ := by
  have : IntermediateField.adjoin k (Set.range η) ≤ ((IntermediateField.adjoin F (Set.range (j ∘ η))).restrictScalars k).comap j :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => IntermediateField.subset_adjoin F (Set.range (j ∘ η)) ⟨i, rfl⟩)
  exact top_le_iff.1 (hj.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun x =>
    this (x := x) (h ▸ IntermediateField.mem_top))))

end transcendence_main_conjectures.valuation_adjoin_evaluation
